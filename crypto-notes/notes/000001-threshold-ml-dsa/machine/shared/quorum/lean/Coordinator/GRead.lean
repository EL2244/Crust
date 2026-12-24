import Coordinator.GBase
import Coordinator.LFormC
/-! Messages in their form are read. -/
namespace Threshold.Moulin.Out.G
open E2E hiding Head PartySlot
open E2E.RO Fields Spec Hon L Classical
variable {o : Ops} {x : Mixed} {n : Nat} {i j : Place} {t : Text}

theorem rr_chop {α : Type} (k : Nat) : ∀ (l : List α) {b : Bytes}, IsBytes b → k * l.length ≤ b.length →
    ∃ (z : List (α × Bytes)) (r : Bytes), z.map (·.1) = l ∧ (∀ a ∈ z, Octs k a.2) ∧ b = (z.map (·.2)).flatten ++ r
  | [], b, _, _ => ⟨[], b, rfl, nofun, rfl⟩
  | a :: l, b, h, e => by
    rw [List.length_cons, Nat.mul_succ] at e
    obtain ⟨z, r, p, q, s⟩ := rr_chop k l (b := b.drop k) (fun u m => h u (List.mem_of_mem_drop m)) (by rw [List.length_drop]; omega)
    refine ⟨(a, b.take k) :: z, r, by rw [List.map_cons, p], List.forall_mem_cons.2 ⟨⟨by rw [List.length_take]; omega,
      fun u m => h u (List.mem_of_mem_take m)⟩, q⟩, ?_⟩
    rw [List.map_cons, List.flatten_cons, List.append_assoc, ← s, List.take_append_drop]
/-- Bytes with values in range start with a text of the form. -/
theorem rr_build {c : Lot} (p : c.R.pk) {b : Bytes} (h : IsBytes b) (l : c.size n i ≤ b.length)
    (v : L.Vals (c.parts n i) (b.drop (64 * (c.form n i).keys))) : ∃ t r, (c.form n i).Fits t ∧ b = t.enc ++ r := by
  have z : ∀ j, (c.form n i).plain j = (0, 0) ∧ (c.form n i).kept j = (0, 0) := fun j => by
    unfold Lot.form Hon.postForm
    repeat' split
    · exact ⟨Hon.SF.piece_zero (.inr p) .., Hon.SF.piece_zero (.inr p) ..⟩
    all_goals exact ⟨rfl, rfl⟩
  unfold Lot.size Lot.parts at *
  generalize c.form n i = F at *
  obtain ⟨ks, r, k1, k2, rfl⟩ := rr_chop 64 (List.replicate F.keys ()) h (by rw [List.length_replicate]; omega)
  have k0 : (ks.map (·.2)).length = F.keys := by rw [List.length_map, ← List.length_map (·.1), k1, List.length_replicate]
  have k3 : ∀ a ∈ ks.map (·.2), Octs 64 a := fun a m => by obtain ⟨u, q, rfl⟩ := List.mem_map.1 m; exact k2 u q
  have k4 : (ks.map (·.2)).flatten.length = 64 * F.keys := by rw [fa_flat fun a m => (k3 a m).1, k0]
  rw [List.drop_left' k4] at v
  obtain ⟨vs, e, s, rfl⟩ := v
  simp only [List.map_eq_cons_iff, List.map_eq_nil_iff] at e
  obtain ⟨v1, _, rfl, e1, v2, _, rfl, e2, v3, _, rfl, e3, v4, _, rfl, e4, rfl⟩ := e
  · simp only [← e1, ← e2, ← e3, ← e4, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_append, k4, List.flatMap_cons,
      List.flatMap_nil, length_body, List.length_nil] at l
    obtain ⟨tg, r, t1, t2, rfl⟩ := rr_chop 32 F.to (b := s) (fun u m => h u (List.mem_append_right _ (List.mem_append_right _ m))) (by omega)
    refine ⟨⟨ks.map (·.2), { sum := v1, ent := v2, tell := v3, give := v4 }, tg⟩, r, ⟨k0, k3, e1 ▸ ⟨rfl, rfl⟩, e2 ▸ ⟨rfl, rfl⟩, e3 ▸ ⟨rfl, rfl⟩,
      e4 ▸ ⟨rfl, rfl⟩, fun j => by rw [(z j).1, (z j).2]; exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩, rfl, rfl, t1, t2⟩, ?_⟩
    have w : ids.flatMap (fun _ : Place => body Vec.nil ++ body Vec.nil) = [] := List.flatMap_eq_nil_iff.2 fun _ _ => rfl
    have u : (tg.flatMap fun y => y.2.map (· % 256)) = (tg.map (·.2)).flatten := by
      rw [List.flatMap_def]; exact congrArg _ (List.map_congr_left fun y m => mod_octs (t2 y m))
    unfold Text.enc encM
    dsimp only
    rw [w, u]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
theorem tag_at (g : Ctx o x) {b : Place → Bytes} (l : ∀ j, Speaks x.c.R n j → 64 * (x.mates n j).length ≤ (b j).length) (s : Speaks x.c.R n i) :
    (x.tags n b i).length = 64 * (x.mates n i).length ∧ tagSum (x.mates n i).length (x.tags n b i) = sumOf ((x.mates n i).map (x.vtag n b · i)) ∧
    ∀ (u : Nat) j, (x.mates n i)[u]? = some j → cut (x.tags n b i) (64 * u) 64 = x.vtag n b j i ∧ (x.vtag n b j i).length = 64 := by
  have v : ∀ j ∈ x.mates n i, (x.vtag n b j i).length = 64 := fun j m => by
    obtain ⟨a, ne⟩ := g.mem.1 m
    have := List.idxOf_lt_length_of_mem (g.mem.2 ⟨s, ne.symm⟩ : i ∈ x.mates n j)
    have := l j a
    rw [Mixed.vtag, cut, List.length_take, List.length_drop]; omega
  have v' : ∀ a ∈ (x.mates n i).map (x.vtag n b · i), a.length = 64 := fun a m => by obtain ⟨j, q, rfl⟩ := List.mem_map.1 m; exact v j q
  have e : x.tags n b i = ((x.mates n i).map (x.vtag n b · i)).flatten ++ [] := by rw [Mixed.tags, List.flatMap_def, List.append_nil]
  have c : ∀ (u : Nat) j, (x.mates n i)[u]? = some j → cut (x.tags n b i) (64 * u) 64 = x.vtag n b j i := fun u j h => by
    rw [e]; exact fa_cut [] (by rw [List.getElem?_map, h]; rfl) v'
  refine ⟨by rw [e, List.append_nil, fa_flat v', List.length_map], congrArg sumOf (List.ext_getElem (by simp [tab]) fun u h1 h2 => ?_),
    fun u j h => ⟨c u j h, v j (List.mem_of_getElem? h)⟩⟩
  simp only [tab, List.getElem_map, List.getElem_range]
  exact c u _ (List.getElem?_eq_getElem _)
theorem rr_strip {z a : Bytes} {y : Y} {w : Bool} (h : IsBytes a) : IsBytes (L.strip o z y i w a) := xor_bytes h (octs_take _ _).2
theorem rr_skip (g : Ctx o x) : skip x n i = (if n = 18 ∧ i ∉ x.c.R.S then 128 else 64) * (x.mates n i).length ∧
    skip x n i = 64 * (x.mates n i).length + if Hon.Goes x.c.R n i then 64 * (x.mates n i).length else 0 := by
  unfold skip
  refine ⟨by simp only [g.goes], ?_⟩
  split <;> omega
/-- The form of a message after round 2. -/
theorem rr_form (g : Ctx o x) (h : 3 ≤ n ∧ n ≤ 20) (c : x.Came o n) (s : Speaks x.c.R n i) :
    let t := L.strip o (tagSum (x.mates n i).length (x.tags n (x.msg o n) i)) (x.rs o n).th i false ((x.msg o n i).drop (skip x n i))
    (x.msg o n i).length = skip x n i + 64 + x.c.size n i ∧ t.take 64 = zeros 64 ∧
      ((x.tags n (x.msg o n) i).length = 64 * (x.mates n i).length → L.Vals (x.c.parts n i) (t.drop (64 + 64 * (x.c.form n i).keys))) := by
  obtain ⟨l, u, op, -⟩ := c i s
  have op := op h.1
  simp only [Mixed.Opens, Bool.false_eq_true, false_or] at op
  have hs := (g.speaks n i).1 s
  unfold Unformed at u
  dsimp only [Mixed.ledger] at u
  rw [if_neg Bool.false_ne_true, if_neg (by omega), if_neg (by omega), if_neg (fun z => z.elim (by omega) fun z => z.2 (by rwa [if_pos z.1] at hs)),
    if_neg (by omega)] at u
  have u := fun z => u ⟨speaks_place s, fun e => by rw [e] at l; exact absurd l (by decide), z⟩
  intro t
  have op' : t.take 64 = zeros 64 := op
  rw [show peers x.c.U x.c.hd i n = x.mates n i from rfl, ← (rr_skip g).1, if_neg (not_not_intro op')] at u
  exact ⟨Classical.not_not.1 fun z => u (.inl z), op', fun e => Classical.not_not.1 fun z => u (.inr ⟨e, .inl z⟩)⟩
theorem rr_two (g : Ctx o x) (b : IsBytes (x.msg o 2 i)) (c : x.Came o 2) (s : Speaks x.c.R 2 i) :
    (formAt x.c.R 2 i).Fits (x.text o 2 i) ∧ x.msg o 2 i = (x.text o 2 i).enc ++ x.binds o i ∧ (x.binds o i).length = boundOf x.c i := by
  obtain ⟨l, u, -⟩ := c i s
  have p := g.par.2.2.1
  unfold Unformed at u
  dsimp only [Mixed.ledger] at u
  rw [if_neg Bool.false_ne_true, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl] at u
  have u := fun z => u ⟨speaks_place s, fun e => by rw [e] at l; exact absurd l (by decide), z⟩
  have u1 : (x.msg o 2 i).length = x.c.size 2 i + 192 * (x.c.seedNo i + (x.mates 2 i).length) := Classical.not_not.1 fun z => u (.inl z)
  have k : (x.c.form 2 i).keys = 0 := if_neg fun z => nomatch z.2.1
  obtain ⟨t, r, f, e⟩ := rr_build (n := 2) (i := i) p b (by omega) (by rw [k]; exact Classical.not_not.1 fun z => u (.inr z))
  have m := (g.len s).1
  rw [if_neg (by omega)] at m
  have q := (text_size p f).2.1
  have bd : boundOf x.c i = 192 * (x.c.seedNo i + (x.mates 2 i).length) := by rw [boundOf, m, Nat.add_comm]
  have et : x.text o 2 i = t := by
    unfold Mixed.text textsOf
    rw [if_neg (not_not_intro (show Speaks (x.c.U.par x.c.hd) 2 i from s)), if_pos rfl, show formAt (x.c.U.par x.c.hd) 2 i = _ from g.form (Nat.le_refl 2) i, e, Form.read_enc f]
  have eb : x.binds o i = r := by
    rw [Mixed.binds, u1, bd, Nat.add_sub_cancel, e, List.drop_left' q]
  rw [et, eb, g.form (Nat.le_refl 2)]
  refine ⟨f, e, ?_⟩
  rw [e, List.length_append] at u1
  omega
theorem read_of (g : Ctx o x) (h : 2 ≤ n ∧ n ≤ 20) (b : ∀ i, Speaks x.c.R n i → IsBytes (x.msg o n i)) (c : x.Came o n) : Read o x n := by
  have mute : ∀ i, ¬ Speaks x.c.R n i → x.text o n i = {} := fun i s => if_pos s
  by_cases e : n = 2
  · subst e
    exact ⟨mute, fun i s => (rr_two g (b i s) c s).1, fun _ i m => have s := (g.speaks 2 i).2 m; (rr_two g (b i s) c s).2, fun z => absurd z (by decide),
      fun _ => ⟨rfl, nofun⟩⟩
  have h3 : 3 ≤ n ∧ n ≤ 20 := by omega
  have p := g.par.2.2.1
  have l : ∀ j, Speaks x.c.R n j → 64 * (x.mates n j).length ≤ (x.msg o n j).length := fun j s => by
    have := (rr_form g h3 c s).1; have := (rr_skip (n := n) (i := j) g).2; omega
  have sm : ∀ i, Speaks x.c.R n i → sums o x n i = sumOf ((x.mates n i).map (x.vtag n (x.msg o n) · i)) := fun i s => (if_neg e).trans (if_pos s)
  have key : ∀ i, Speaks x.c.R n i → (formAt x.c.R n i).Fits (x.text o n i) ∧ sums o x n i = tagSum (x.mates n i).length (x.tags n (x.msg o n) i) ∧
      (x.msg o n i).length = skip x n i + 64 + (x.text o n i).enc.length ∧
      L.strip o (sums o x n i) (x.rs o n).th i false ((x.msg o n i).drop (skip x n i)) = zeros 64 ++ (x.text o n i).enc := fun i s => by
    obtain ⟨a1, a2, -⟩ := tag_at g l s
    obtain ⟨f1, f2, f3⟩ := rr_form g h3 c s
    have f3 := f3 a1
    have es := (sm i s).trans a2.symm
    rw [← es] at f2 f3
    have et : x.text o n i = (x.c.form n i).read ((L.strip o (sums o x n i) (x.rs o n).th i false ((x.msg o n i).drop (skip x n i))).drop 64) := by
      unfold Mixed.text textsOf
      rw [if_neg (not_not_intro (show Speaks (x.c.U.par x.c.hd) n i from s)), if_neg e, show formAt (x.c.U.par x.c.hd) n i = _ from g.form h.1 i, (rr_skip g).2, sm i s]
      rfl
    have by' : IsBytes (L.strip o (sums o x n i) (x.rs o n).th i false ((x.msg o n i).drop (skip x n i))) :=
      rr_strip fun u m => b i s u (List.mem_of_mem_drop m)
    have ln := strip_len (o := o) (sums o x n i) (x.rs o n).th i false ((x.msg o n i).drop (skip x n i))
    generalize L.strip o (sums o x n i) (x.rs o n).th i false ((x.msg o n i).drop (skip x n i)) = z at *
    rw [List.length_drop] at ln
    obtain ⟨t, r, f, q⟩ := rr_build (n := n) (i := i) (b := z.drop 64) p (fun u m => by' u (List.mem_of_mem_drop m)) (by rw [List.length_drop]; omega)
      (by rwa [List.drop_drop])
    have sz := (text_size p f).2.1
    have r0 : r = [] := List.eq_nil_of_length_eq_zero (by have := congrArg List.length q; rw [List.length_drop, List.length_append] at this; omega)
    rw [q, Form.read_enc f] at et
    rw [et, g.form h.1]
    exact ⟨f, es, by omega, by rw [← f2, ← List.append_nil t.enc, ← r0, ← q, List.take_append_drop]⟩
  refine ⟨mute, fun i s => (key i s).1, fun z => absurd z e, fun _ i s => (key i s).2, fun j => ?_⟩
  rw [if_neg e]
  by_cases s : Speaks x.c.R n j
  · rw [sm j s]
    refine octs_sumOf fun a m => ?_
    obtain ⟨u, q, rfl⟩ := List.mem_map.1 m
    obtain ⟨k, lt⟩ := List.getElem?_of_mem q
    exact ⟨((tag_at g l s).2.2 k _ lt).2, ib_cut (b _ (g.mem.1 q).1) _ _⟩
  · rw [show sums o x n j = List.replicate 64 0 from (if_neg e).trans (if_neg s)]
    exact ⟨List.length_replicate, fun u m => by rw [List.eq_of_mem_replicate m]; decide⟩
theorem rr_flat {l : List Bytes} (h : ∀ a ∈ l, IsBytes a) : IsBytes l.flatten := fun u m => let ⟨a, p, q⟩ := List.mem_flatten.1 m; h a p u q
theorem rr_encM (m : Inner) : IsBytes (encM m) :=
  have b : ∀ v, IsBytes (body v) := fun _ => ib_app (ib_encP _) (ib_encQ _)
  ib_app (ib_app (ib_app (ib_app (ib_app (b _) (b _)) (b _)) (b _)) (ib_flat fun _ _ => ib_app (b _) (b _))) (ib_flat fun _ _ u k => by
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 k; exact Nat.mod_lt _ (by decide))
theorem Sat.bytes {P : SP} (g : Ctx o x) (s : Speaks x.c.R n i) (h : Sat o x n i P t) : IsBytes (x.msg o n i) ∧ 1 < (x.msg o n i).length := by
  have k : IsBytes t.keys.flatten := rr_flat fun a m => (h.fit.2.1 a m).2
  have out := h.out
  have l := (g.len s).2.1
  split at out
  · next e =>
    subst e
    rw [out, List.length_append, binds_len, h.run.1, List.length_map]
    refine ⟨ib_app (ib_app k (rr_encM _)) (rr_flat fun a m => ?_), by omega⟩
    rcases List.mem_append.1 m with m | m <;> (obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact (octs_take _ _).2)
  · rw [out.1, (sealed_parts ..).1]
    refine ⟨ib_app (ib_app (ib_flat fun a m => ?_) (rr_flat fun a m => ?_)) (xor_bytes (ib_app (ib_app (fun u m => ?_) k) (rr_encM _)) (octs_take _ _).2), by omega⟩
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact (octs_take _ _).2
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 m; exact (octs_take _ _).2
    · rw [List.eq_of_mem_replicate m]; decide
theorem rr_calm {P : SP} {b : Place → Bytes} {y : Y} {w : Bool} (g : Ctx o x) (s : Speaks x.c.R n i) (c : x.Calm o n b y w) (a : x.hon i)
    (l : ∀ j, Speaks x.c.R n j → 64 * (x.mates n j).length ≤ (b j).length) (e : P.i = i ∧ P.pk = x.key o i) : CalmT o P y w (x.mates n i) (x.tags n b i) := by
  have c := c i a s (tag_at g l s).1
  unfold CalmT CalmS sumKey at *
  rw [g.start (speaks_place s)] at c
  rw [e.1, e.2]
  exact c
theorem Sat.heard (g : Ctx o x) (h2 : 2 ≤ n) (s : Speaks x.c.R n i) (r : Read o x n) (c : 3 ≤ n → x.Calm o n (x.msg o n) (x.rs o n).th false)
    (b : x.hon i) (h : Sat o x n i (proc o x n i) t) : Heard o x n i := by
  have out := h.out
  split at out
  · next e =>
    subst e
    obtain rfl : x.text o 2 i = t := text_pre (r.fit i s) h.fit ((r.two rfl i (speaks_place s)).1.symm.trans out)
    exact ⟨h, rfl⟩
  · next e =>
    obtain ⟨r1, -, r3⟩ := r.shut (by omega) i s
    have c := (rr_calm g s (c (by omega)) b (fun j z => by have := (r.shut (by omega) j z).2.1; have := (rr_skip (n := n) (i := j) g).2; omega) ⟨h.me, h.pk⟩).1
    obtain ⟨o1, o2⟩ := out
    rw [h.th] at o1 o2
    have p := (sealed_parts (o := o) (P := proc o x n i) (x.rs o n).th false (x.mates n i) (if Hon.Goes x.c.R n i then x.mates n i else []) (t.m, t.tags) t.keys).2.1
    rw [← o1, show 64 * (x.mates n i).length + 64 * (if Hon.Goes x.c.R n i then x.mates n i else []).length = skip x n i by
      rw [(rr_skip g).2]; split <;> rfl] at p
    rw [p, r1] at r3
    have hd := plain_head (t.m, t.tags) t.keys
    have z := c.opens hd.1 (by rw [h.me] at r3 ⊢; rw [r3]; exact List.take_left' List.length_replicate)
    rw [z, h.me, strip_strip] at r3
    have q : t.enc ++ [] = (x.text o n i).enc ++ [] := by
      rw [List.append_nil, List.append_nil, show t.enc = _ from hd.2.symm, r3]; exact List.drop_left' List.length_replicate
    obtain rfl : t = x.text o n i := text_pre h.fit (r.fit i s) q
    exact ⟨h, by rw [if_neg e, r1, z, o2]⟩
end Threshold.Moulin.Out.G
