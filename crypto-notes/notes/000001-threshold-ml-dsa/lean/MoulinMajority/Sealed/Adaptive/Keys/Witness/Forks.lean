import MoulinMajority.Sealed.Adaptive.Keys.Witness.Changed
import MoulinMajority.Proof.AlgSeats
/-! # Copies of some members, and the later fall of the others -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sealed.Seen (markAt)
open MoulinMajority.Sealed.Keys.Seen (wishes inner)
variable {G : Setup} {o : Tables G} {W : Gear G} {dec : Bytes → Inner G} {K : Party G × Party G → Dig} {h x : Party G → Dig} {i j g : Party G} {z : Both W}
  {δ : Party G → Bool → Party G → Vals}

/-! ## Two messages of round 3 give a point -/
theorem point_ne (hG : Ready G) (j : Party G) : (G.point j : Moulin.Fp) ≠ 0 := fun e => by
  have := Nat.le_of_dvd (hG.1.1 j).1 ((ZMod.natCast_eq_zero_iff ..).1 e)
  have := (hG.1.1 j).2
  simp only [Moulin.P] at *; omega
theorem weight_ne (hG : Ready G) (m : i ∈ (born G).dealers) : (weightIn (born G).dealers.toFinset i).1 ≠ 0 := by
  have sub {j} (m : j ∈ (born G).dealers.toFinset) : j ∈ G.members 0 := MoulinMajority.dealers_subset (born₀ G) m
  rw [weightIn, if_pos (List.mem_toFinset.2 m), weight, Prod.fst_prod]
  refine prod_ne_zero_iff.2 fun b hb => ?_
  have hb' : b ∈ (born G).dealers.toFinset.erase i := by convert hb
  simp only [Prod.fst_mul, Prod.fst_sub, Prod.fst_natCast, Prod.fst_inv, Nat.cast_zero, zero_sub]
  refine mul_ne_zero (neg_ne_zero.2 (point_ne hG b)) (inv_ne_zero (sub_ne_zero.2 fun e => ne_of_mem_erase hb' ((hG.1.2 0).1.injOn (sub (mem_of_mem_erase hb')) (sub (List.mem_toFinset.2 m)) ?_)))
  have := (ZMod.natCast_eq_natCast_iff' ..).1 e
  have a := (hG.1.1 i).2
  have c := (hG.1.1 b).2
  rwa [Nat.mod_eq_of_lt (by simp only [Moulin.P]; omega), Nat.mod_eq_of_lt (by simp only [Moulin.P]; omega), eq_comm] at this
theorem points_moved (m : i ∈ (born G).dealers) (T part) (e : Bool → Party G → Vals) (n : ℕ) : let t := born₀ G
    (t.plan.points t i (holding' T i (part + e)) false n).1 = (t.plan.points t i (holding' T i part) false n).1 + moved i e n := by
  intro t
  have m' : i ∈ t.holders false := m
  unfold MoulinMajority.Plan.points
  rw [if_pos m', if_pos m']
  show _ = _ + (t.plan.outputs t false t.dealers (fun j => if t.Unseeded false j i then e false j else 0) n).1
  simp only [MoulinMajority.Plan.outputs, cut]
  split_ifs
  swap; · exact (add_zero _).symm
  rw [← Prod.fst_add, ← sum_add_distrib]
  refine congrArg Prod.fst (sum_congr rfl fun j _ => ?_)
  rw [← mul_add]
  refine congrArg _ ?_
  by_cases u : j = i
  · rw [if_pos u, if_pos u, if_neg fun v => v.2.2.1 u.symm]; exact (add_zero _).symm
  rw [if_neg u, if_neg u]
  split_ifs
  · simp only [holding', Pi.sub_apply, Pi.add_apply]; ring
  · exact (add_zero _).symm
theorem solved_point (hG : Ready G) (m : i ∈ (born G).dealers) (T part) (e : Bool → Party G → Vals) {n} (hn : n < (born G).plan.signs) (ne : moved i e n ≠ 0) :
    solved i (moved i e n) ((third i).body (holding' T i part)).up ((third i).body (holding' T i (part + e))).up n =
      ((born G).plan.points (born G) i (holding' T i part).up false n).1 := by
  have sum (u) : (((third i).body (holding' T i u)).up.sum n).1 = (weightIn (born G).dealers.toFinset i).1 * ((born₀ G).plan.points (born₀ G) i (holding' T i u) false n).1 ^ 2 +
      (MoulinMajority.padOver (G := Old G) i (born G).dealers.toFinset (fun j => (T i j, T j i)) (.opening (.ofNat 32 3)) n).1 := if_pos hn
  have := weight_ne hG m
  have two : (2 : Moulin.Fp) ≠ 0 := by decide
  rw [solved, sum, sum, points_moved m, show ((born G).plan.points (born G) i (holding' T i part).up false n).1 = ((born₀ G).plan.points (born₀ G) i (holding' T i part) false n).1 from rfl]
  field_simp
  ring
theorem some_move (hG : Ready G) (two : 2 ≤ G.f 0) : ∃ δ : Party G → Bool → Party G → Vals, ∀ i ∈ (born G).dealers, ∀ n < (born G).plan.signs, moved i (δ i) n ≠ 0 := by
  have len : (born G).dealers.length = 2 * G.f 0 + 1 := (MoulinMajority.dealers_length (tie_ok.1 hG.1) (born_ok hG)).trans (if_pos rfl)
  have nd : (born G).dealers.Nodup := MoulinMajority.dealers_nodup (born₀ G)
  have one (i) (m : i ∈ (born G).dealers) : ∃ j, (born G).Unseeded false j i := by
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem m
    have hb : (a + 1) % (born G).dealers.length < (born G).dealers.length := Nat.mod_lt _ (by omega)
    have md : (a + 1) % (born G).dealers.length = if a + 1 < 2 * G.f 0 + 1 then a + 1 else 0 := by
      rw [len]; split_ifs with u
      exacts [Nat.mod_eq_of_lt u, by rw [show a + 1 = 2 * G.f 0 + 1 by omega, Nat.mod_self]]
    refine ⟨_, List.getElem_mem hb, m, fun e => ?_, fun e => ?_⟩
    · have := (nd.getElem_inj_iff).1 e
      rw [md] at this; split_ifs at this <;> omega
    · rw [Task.seeded, show (born G).holders false = (born G).dealers from rfl, ite_self, nd.idxOf_getElem] at e
      obtain ⟨k, hk, e⟩ := List.mem_take_iff_getElem.1 e
      rw [List.getElem_rotate] at e
      have e := (nd.getElem_inj_iff).1 e
      have hk : k < G.f 0 + 1 := (lt_min_iff.1 hk).1
      rw [md, len] at e
      split_ifs at e
      · rcases lt_or_ge (k + (a + 1 + 1)) (2 * G.f 0 + 1) with u | u
        · rw [Nat.mod_eq_of_lt u] at e; omega
        · rw [Nat.mod_eq_sub_mod u, Nat.mod_eq_of_lt (by omega)] at e; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at e; omega
  choose! j hj using one
  refine ⟨fun i _ l => if l = j i then 1 else 0, fun i m n hn => ?_⟩
  have lt : n < ((born G).plan.count (born G) false).1 := hn.trans_le (by show _ ≤ _ + _ + 32 + _ + _; omega)
  simp only [moved, Plan.outputs, cut, if_pos lt]
  rw [sum_eq_single (j i) (fun l _ u => by simp [u]) fun u => (u (List.mem_toFinset.2 (hj i m).1)).elim]
  simpa [hj i m] using fun u => (point_ne hG _ u).elim

/-! ## The run -/
theorem copy_at {s} {d : Desk G} (free : d.procs 1 = none) : stepAt W o (s, d) i (.inr (.copy 0 1)) = ({}, s, { d with procs := update d.procs 1 (d.procs 0) }) := by
  show (({} : Said G), s, (if d.procs 1 = none then _ else d)) = _
  rw [if_pos free]
variable {E : Finset (Party G)}
variable (o W K h x) in
def branchHash (change : Party G → (Bool → Party G → Vals) → Bool → Party G → Vals) : Dig :=
  nextHash o (firstHash o (ridAt o W K h x) (trueCts o W K h x)) (streamsAt o (fun p => trueKey W o K h x p.1 p.2) (ridAt o W K h x)) change
variable (o W dec K h x E δ) in
/-- The state after both branches. -/
structure Split (K' : Party G × Party G → Dig) (m : Party G → Inner G) (th₀ th : Dig) (w₀ w : Party G → MoulinMajority.Sealed.Keys.Said (Old G)) (z : Both W) : Prop where
  start : (ran o (starting W) (opening W K h x)).1 = firstWords o W (born₀ G) (firstStores W K h x)
  keys : K' = fun p => trueKey W o K h x p.1 p.2
  run : ran o (starting W >>= forking W dec E δ) (opening W K h x) = ((m, (th₀, fun k => (w₀ k).up), th, fun k => (w k).up), z.w)
  hashes : th₀ = branchHash o W K h x (fun _ v => v) ∧ th = branchHash o W K h x fun k v => v + δ k
  first : ∀ k ∈ G.members 0, ∃ b u, Seals o dec K' th₀ k (w₀ k) b u
  (taken : z.Taken) (clean : ∀ k, ¬ z.w.log.Corrupt k)
  marks : ∀ t r, Ran z.w.log t r ↔ t = born G ∧ r = ridAt o W K h x
  line : ∀ k ∈ G.members 0, (ages z.w.log k (ridAt o W K h x)).Nodup ↔ k ∉ E
  good : ∀ g ∈ G.members 0, g ∉ E → w g = {} ∧ ∃ a : MoulinMajority.Sealed.Keys.Seat (Old G), (z.held g).2.procs 0 = some a.up ∧ ∀ j, keyAt o W g (z.held g).1 j (upRing a.ring j) = K' (pairOf g j)
  seat : ∀ k ∈ E, ∃ T part u, ∃ a a' : MoulinMajority.Sealed.Keys.Seat (Old G), (m k).1 = ((third k).body (holding' T k part)).up ∧
    Seals o dec K' th k (w k) ((third k).body (holding' T k (part + δ k))) u ∧ (z.held k).2.procs 0 = some a.up ∧ (z.held k).2.procs 1 = some a'.up ∧
    Thirded k (holding' T k part) a.proc.memory ∧ Thirded k (holding' T k (part + δ k)) a'.proc.memory
theorem forked_run (hG : Ready G) (hW : Undoes W dec) (ok : Unfailing W o h x) (sub : E ⊆ G.members 0) : ∃ K' m th₀ th w₀ w z, Split o W dec K h x δ E K' m th₀ th w₀ w z := by
  obtain ⟨z₁, r₁, t₁, c₁, h₁, s₁⟩ := start_born (o := o) (W := W) (K := K) (h := h) (x := x) (M := Only o W K h x) (rid := ridAt o W K h x) hG tidy_opening
    (fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩) fun _ => rfl
  let K' (p : Party G × Party G) := trueKey W o K h x p.1 p.2
  have hK (i) (m : i ∈ G.members 0) (j) : _ = K' _ := true_keys' (K := K) ok m j
  obtain ⟨y, z₂, r₂, e₂, t₂, c₂, h₂, now⟩ := greet_born (dec := dec) (K₁ := K) (K' := fun _ => K') t₁ h₁ s₁ (trueCts o W K h x) hK
  let all := everyone (born G)
  have mem {k} : k ∈ all ↔ k ∈ G.members 0 := by rw [show all = _ from everyone_born]
  have sub' : E ⊆ all := fun _ c => mem.2 (sub c)
  obtain ⟨z₃, r₃, w₃⟩ := runs_toEach (o := o) (s := E) (x := fun _ => .copy 0 1) (y := fun _ => {})
    (d := fun k => ((z₂.held k).1, { (z₂.held k).2 with procs := update (z₂.held k).2.procs 1 ((z₂.held k).2.procs 0) })) t₂.taken (fun k _ => copy_at ((h₂ k).2.2 1 one_pos)) fun _ _ => rfl
  have t₃ := t₂.went w₃ le_rfl (fun _ _ => nofun) fun k _ => ⟨t₂.armed k, [], (List.append_nil _).symm, rfl⟩
  have s₃ (k) : (z₃.held k).1 = laterStores o W K h x k ∧ (z₃.held k).2.procs 0 = (z₂.held k).2.procs 0 := by
    rw [w₃.held]; split_ifs
    exacts [⟨(h₂ k).1, rfl⟩, ⟨(h₂ k).1, rfl⟩]
  obtain ⟨th, r, w, z₄, a, e₄, r₄, r₅, w₄, -, fin⟩ := third_run (q := 0) hG hW now t₃.taken t₃.armed subset_rfl (fun k _ => (s₃ k).2) (K' := fun _ => K')
    (fun k c => (s₃ k).1 ▸ hK k (mem.1 c)) fun _ v => v
  have t₄ := t₃.third ⟨rfl, rfl⟩ w₄ fun k c => ⟨(fin k c).2.1, (fin k c).2.2.1⟩
  have s₄ (k) (c : k ∈ all) : (z₄.held k).1 = laterStores o W K h x k ∧ (z₄.held k).2.procs 0 = some (a k).up ∧ (k ∈ E → (z₄.held k).2.procs 1 = (z₂.held k).2.procs 0) := by
    rw [w₄.held, if_pos c]
    refine ⟨(s₃ k).1, rfl, fun u => (?_ : (z₃.held k).2.procs 1 = _)⟩
    rw [w₃.held, if_pos u]; rfl
  obtain ⟨th', r', w', z₅, a', e₆, r₆, r₇, w₅, off, fin'⟩ := third_run (q := 1) hG hW now t₄.taken t₄.armed sub' (fun k c => (s₄ k (sub' c)).2.2 c)
    (K' := fun _ => K') (fun k c => (s₄ k (sub' c)).1 ▸ hK k (sub c)) fun k v => v + δ k
  have c₃ (k) : ¬ z₃.w.log.Corrupt k := fun u => nomatch (((c₁.trans (c₂.trans w₃.calmly)).2 k).1.1 u)
  have c₄ (k) : ¬ z₄.w.log.Corrupt k := (w₄.corrupt k).not.2 (c₃ k)
  have clean (k) : ¬ z₅.w.log.Corrupt k := (w₅.corrupt k).not.2 (c₄ k)
  have add {y : MoulinMajority.Sealed.Keys.Said (Old G)} (e : y.mark = some (born₀ G, ridAt o W K h x, 1)) : adds y.up (ridAt o W K h x) = [1] := by
    simp [adds, MoulinMajority.Sealed.Keys.Said.up, e]
  refine ⟨K', fun k => openedAt o k dec th (w k).up (sumIn all (fun k => (w k).up) k), th, th', w, w', z₅, congrArg (·.1) (ran_of_runs r₁ t₁.taken fun k u => nomatch (c₁.2 k).1.1 u), rfl, ran_of_runs ((runs_then o r₁).trans ((runs_then o r₂).trans ((runs_then o r₃).trans
    ((runs_then o ((runs_then o r₄).trans ((runs_then o r₅).trans (runs_pure o (_, _) z₄)))).trans ((runs_then o (runs_each o fun _ => runs_openBy ..)).trans ((runs_then o r₆).trans
      ((runs_then o r₇).trans rfl))))))) w₅.taken clean, ⟨e₄.trans (by rw [e₂]; rfl), e₆.trans (by rw [e₂]; rfl)⟩, fun k c => ⟨_, _, (fin k (mem.2 c)).1⟩, w₅.taken, clean, fun t r => ⟨fun ⟨k, _, _, _, _, _, m, e⟩ => ?_, fun ⟨u, v⟩ => ?_⟩, fun k c => ?_,
    fun g mg u => ⟨off g u, a g, ?_⟩, fun k c => ?_⟩
  · rcases (w₅.events _).1 m with m | ⟨l, c, -, b⟩
    · exact t₄.marks _ _ ⟨_, _, _, _, _, _, m, e⟩
    · cases b
      simp only [MoulinMajority.Sealed.Keys.Said.up, (fin' k c).2.1] at e
      cases e; exact ⟨rfl, rfl⟩
  · obtain ⟨g, mg⟩ := hG.2.1
    exact ⟨g, _, _, _, 1, _, (w₅.events _).2 (.inl ((w₄.events _).2 (.inr ⟨g, mem.2 mg, c₃ g, rfl⟩))), by
      simp only [MoulinMajority.Sealed.Keys.Said.up, (fin g (mem.2 mg)).2.1, u, v]; rfl⟩
  · rw [w₅.ages]
    by_cases u : k ∈ E
    · rw [if_pos ⟨u, c₄ k⟩, add (fin' k u).2.1, w₄.ages, if_pos ⟨mem.2 c, c₃ k⟩, add (fin k (mem.2 c)).2.1]
      exact iff_of_false (by simp) (not_not.2 u)
    · rw [if_neg fun v => u v.1]; exact iff_of_true (t₄.line ..).1 u
  · rw [w₅.held, if_neg u, (s₄ g (mem.2 mg)).1, (fin g (mem.2 mg)).2.2.2.1]; exact ⟨(s₄ g (mem.2 mg)).2.1, hK g mg⟩
  · have c₀ := sub' c
    refine ⟨_, _, _, a k, a' k, (fin k c₀).1.opens (congrArg total (List.map_congr_left fun l m => ?_)), (fin' k c).1, ?_, ?_, (fin k c₀).2.2.2.2.1, (fin' k c).2.2.2.2.1⟩
    · have m' := (mem_sort _).1 m
      exact (fin l (mem_of_mem_erase m')).1.tag rfl (mem_erase.2 ⟨(ne_of_mem_erase m').symm, c₀⟩)
    · rw [w₅.held, if_pos c]; exact (s₄ k c₀).2.1
    · rw [w₅.held, if_pos c]; rfl
/-- The view tags of g on the hash y are 1 and all others 0, and the stream under a seal shows the first byte of its sum. -/
def counting (o : Tables G) (g : Party G) (y : Dig) : Tables G
  | .inl (.inr (.keyed _ (.mark _ a _ v))) => fun _ => if a = g ∧ v = y then 1 else 0
  | .inl (.inr (.cover _ v ..)) => fun _ => v 0
  | z => o z
theorem near_counting {y} : Varies o (counting o g y) := fun z => by
  rcases z with (_ | _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ <;> first | exact .inl rfl | exact .inr rfl
theorem hash_counting {y change} : branchHash (counting o g y) W K h x change = branchHash o W K h x change := rfl
theorem Split.opened {C K' m th₀ th w₀ w} (s : Split o W dec K h x δ (G.members 0 \ C) K' m th₀ th w₀ w z) (hG : Ready G) {w' : Words G}
    (tags : ∀ l ∈ C, ∃ c, (w' l).word = .sealed ((others (everyone (born G)) l).map fun k => markAt (inner (oldTable o K')) 0 .view l k th, c)) (same : ∀ l ∉ C, w' l = (w l).up)
    {z' : Config (layered W)} (st : z'.state = z.w.state) (mi : i ∈ G.members 0 \ C) :
    Opened o z' i (δ i) th (w i).up w' (m i).1 (openedAt o i dec th (w' i) (sumIn (everyone (born G)) w' i)).1 := by
  have all {k} : k ∈ everyone (born G) ↔ k ∈ G.members 0 := by rw [everyone_born]
  obtain ⟨T, part, u, b, b', e₀, sl, p₀, p₁, t₀, t₁⟩ := s.seat i mi
  have sum : sumIn (everyone (born G)) w' i = total ((others (everyone (born G)) i).map fun k => o (.inl (.inr (.keyed (K' (pairOf k i)) (.mark .view k i th))))) := by
    refine congrArg total (List.map_congr_left fun l ml => ?_)
    have ml' := (mem_sort _).1 ml
    have mi' := mem_erase.2 ⟨(ne_of_mem_erase ml').symm, all.2 (mem_sdiff.1 mi).1⟩
    by_cases v : l ∈ C
    · obtain ⟨c, e⟩ := tags l v
      simp only [tagIn, e]
      exact congrArg (·.getD 0) (MoulinMajority.Sealed.Seen.lookup_zip (G := Old G) (fun k => markAt (inner (oldTable o K')) 0 .view l k th) ((mem_sort (· ≤ ·)).2 mi'))
    · obtain ⟨_, _, _, _, _, -, sl', -⟩ := s.seat l (mem_sdiff.2 ⟨all.1 (mem_of_mem_erase ml'), v⟩)
      exact sl'.tag (same l v) mi'
  have e₁ : (openedAt o i dec th (w' i) (sumIn (everyone (born G)) w' i)).1 = ((third i).body (holding' T i (part + δ i))).up := by
    rw [same i (mem_sdiff.1 mi).2]; exact sl.opens sum
  have st' : z'.state i = z.held i := (congrFun st i).trans (s.taken.stands (s.clean i))
  have q₀ := (congrArg (·.2.procs 0) st').trans p₀
  refine ⟨sl.open sum, e₀ ▸ t₀.sent q₀, e₁ ▸ t₁.sent ((congrArg (·.2.procs 1) st').trans p₁), fun a' ma r mr n hn d ne => ?_⟩
  cases q₀.symm.trans ma
  obtain ⟨r₀, em, ow, -⟩ := t₀
  cases (congrArg (fun m => (upMemory m).batch) em).symm.trans mr
  rw [e₀, e₁, solved_point hG d T part _ hn ne, ← ow]; rfl
theorem Split.budget {C K' m th₀ th w₀ w} (s : Split o W dec K h x δ (G.members 0 \ C) K' m th₀ th w₀ w z) (sub : C ⊆ G.members 0) (mg : g ∈ C) : Budget z.w.log := by
  refine ⟨(fallen_none s.clean ▸ bears_none : G.Bears (fallen z.w.log)), fun t r v => ?_⟩
  obtain ⟨rfl, rfl⟩ := (s.marks ..).1 v
  exact ⟨g, everyone_born ▸ sub mg, s.clean g, (s.line g (sub mg)).2 fun v => (mem_sdiff.1 v).2 mg⟩
theorem goodFalls : GoodFalls := by
  refine fun G hG => ⟨fun W dec o K h x δ C sub => ?_, some_move hG⟩
  intro E _ ⟨g, mg⟩ few hW ok
  have out {k} (m : k ∈ G.members 0) : k ∉ E ↔ k ∈ C := by simp [E, m]
  have all {k} : k ∈ everyone (born G) ↔ k ∈ G.members 0 := by rw [everyone_born]
  obtain ⟨K', m, th₀, th, w₀, w, z, s⟩ := forked_run (K := K) (δ := δ) (E := E) hG hW ok sdiff_subset
  refine ⟨_, z.w, ridAt o W K h x, mem_of_ran o s.run, fallen_none s.clean, s.budget sub mg, (s.marks ..).2 ⟨rfl, rfl⟩,
    fun i mi => (and_iff_right (s.clean i)).trans ((s.line i mi).trans (out mi)), ?_, ?_⟩
  · have st (k) := s.taken.stands (s.clean k)
    obtain ⟨z', r, same, ev, ag⟩ := ran_falls (o := o) C id injective_id z.w s.clean
    have fl (k) : z'.log.Corrupt k ↔ k ∈ C := by simpa [Log.Corrupt, ev] using fun v => (s.clean k v).elim
    have fl' : fallen z'.log = C := by ext k; rw [mem_fallen, fl]
    have rn (t rid) : Ran z'.log t rid ↔ Ran z.w.log t rid := by simp [Ran, ev]
    let tags (g : Party G) := (others (everyone (born G)) g).map fun k => markAt (inner (oldTable o K')) 0 .view g k th
    have close (g) (mg : g ∈ C) : ∃ c, answers o W g (z.w.state g).1 (.old (((z.w.state g).2.procs 0).elim (fun _ => none) (·.ring)) (.close .view th (everyone (born G)) false [])) = (tags g, c) := by
      obtain ⟨-, a, pa, hK⟩ := s.good g (sub mg) ((out (sub mg)).2 mg)
      rw [st, pa]
      exact ⟨_, (agree (w := False) hK nofun (.old a.ring (.close .view th (everyone (born G)) false [])) rfl).trans
        (MoulinMajority.Sealed.Seen.wants_close' MoulinMajority.Sealed.Keys.Seen.keyed_bare ..)⟩
    choose! c hc using close
    let w' (k : Party G) : Said G := if k ∈ C then { word := .sealed (tags k, c k) } else (w k).up
    refine ⟨(w', fun i => openedAt o i dec th (w' i) (sumIn (everyone (born G)) w' i)), z', mem_of_ran o ((ran_then o r).trans ((ran_then o (ran_each o (v := w') fun k => ?_)).trans
      ((ran_map ..).trans (by rw [openAll, ran_each o fun _ => ran_openBy ..])))), fl', ⟨?_, fun t rid v => ?_⟩, fun b => ?_, fun i mi => ?_⟩
    · dsimp only [id, w']; split_ifs with v
      · rw [Option.elim_some, ran_map, ran_oracles, reads_serve (reads_wish _ _ (by intro _ _ _ v; cases v))]
        exact congrArg (fun y : Closed => (({ word := .sealed y } : Said G), z')) (hc k v)
      · rfl
    · refine (fl' ▸ fun ρ => ?_ : G.Bears (fallen z'.log))
      by_cases v : ρ = 0
      · exact v ▸ (card_le_card inter_subset_right).trans few
      · rw [eq_empty_of_forall_notMem (s := G.members ρ ∩ C) fun k m => v ((mem_filter.1 (mem_inter.1 m).1).2.symm.trans (mem_filter.1 (sub (mem_inter.1 m).2)).2)]; exact Nat.zero_le _
    · obtain ⟨rfl, rfl⟩ := (s.marks ..).1 ((rn ..).1 v)
      exact card_le_card fun k m => mem_sdiff.2 ⟨(mem_filter.1 m).1, (fl k).not.1 (mem_filter.1 m).2.1⟩
    · obtain ⟨k, mk, up, nd⟩ := b.2 _ _ ((rn ..).2 ((s.marks ..).2 ⟨rfl, rfl⟩))
      exact up ((fl k).2 ((out (all.1 mk)).1 ((s.line k (all.1 mk)).1 (ag .. ▸ nd))))
    · exact s.opened hG (fun l v => ⟨_, congrArg Said.word (if_pos v)⟩) (fun l v => if_neg v) same mi
  · obtain ⟨K', m, th₁, th₂, w₀, w, z, s'⟩ := forked_run (o := counting o g th) (K := K) (δ := δ) (E := E) hG hW ok sdiff_subset
    obtain rfl : th₁ = th₀ := s'.hashes.1.trans (hash_counting.trans s.hashes.1.symm)
    obtain rfl : th₂ = th := s'.hashes.2.trans (hash_counting.trans s.hashes.2.symm)
    refine ⟨_, near_counting, _, z.w, mem_of_ran _ s'.run, rfl, rfl, fun i c => ?_⟩
    obtain ⟨_, _, _, _, _, -, sl, -⟩ := s'.seat i c
    have shut (v : Words G) (e : ∀ l ∈ G.members 0, l ≠ i → l ∈ C → tagIn (everyone (born G)) v i l = 0) (e' : ∀ l ∉ C, v l = (w l).up) :
        Shut (counting o g th₂) th₂ (w i).up i (sumIn (everyone (born G)) v i) := by
      have gi : g ≠ i := fun e => (mem_sdiff.1 c).2 (e ▸ mg)
      refine sl.shut (fun _ => rfl) (total_apart (j := g) (sort_nodup ..) ((mem_sort _).2 (mem_erase.2 ⟨gi, all.2 (sub mg)⟩)) (fun l ml q => ?_) ?_)
      · have ml' := (mem_sort _).1 ml
        by_cases u : l ∈ C
        · rw [e l (sub u) (ne_of_mem_erase ml') u]; exact funext fun _ => (if_neg fun y => q y.1).symm
        obtain ⟨_, _, _, _, _, -, sl', -⟩ := s'.seat l (mem_sdiff.2 ⟨all.1 (mem_of_mem_erase ml'), u⟩)
        exact sl'.tag (e' l u) (mem_erase.2 ⟨(ne_of_mem_erase ml').symm, all.2 (mem_sdiff.1 c).1⟩)
      · rw [e g (sub mg) gi mg]; exact fun e => absurd (e.trans (if_pos ⟨rfl, rfl⟩)) (by decide)
    refine ⟨shut _ (fun l ml _ u => by simp only [tagIn, (s'.good l ml ((out ml).2 u)).1]; rfl) fun _ _ => rfl, fun ne => shut _ (fun l ml li u => ?_) fun _ u => if_neg u⟩
    obtain ⟨_, _, sl'⟩ := s'.first l ml
    exact (sl'.tag (if_pos u) (mem_erase.2 ⟨li.symm, all.2 (mem_sdiff.1 c).1⟩)).trans (funext fun _ => if_neg fun y => ne y.2)
theorem ran_mapM {α β : Type} {f : α → Net W β} {v : α → β} {c} (l : List α) (e : ∀ a ∈ l, ran o (f a) c = (v a, c)) : ran o (l.mapM f) c = (l.map v, c) := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.mapM_cons, ran_then o (e a (List.mem_cons_self ..)), ran_then o (ih fun b m => e b (List.mem_cons_of_mem _ m))]; rfl
theorem brokenKem : BrokenKem := by
  intro G hG W dec peek o K h x δ C sub E ⟨g, mg⟩ hW ok pk
  obtain ⟨K', m, th₀, th, w₀, w, z, s⟩ := forked_run (K := K) (δ := δ) (E := E) hG hW ok sdiff_subset
  let w' (k : Party G) : Said G := if k ∈ C then { word := .sealed ((others (everyone (born G)) k).map fun l => markAt (inner (oldTable o K')) 0 .view k l th, [], []) } else (w k).up
  have r := s.run
  rw [ran_bind, s.start] at r
  refine ⟨((m, (th₀, fun k => (w₀ k).up), th, fun k => (w k).up), w', fun i => openedAt o i dec th (w' i) (sumIn (everyone (born G)) w' i)), z.w, mem_of_ran o ((ran_bind ..).trans ?_), fallen_none s.clean, s.budget sub mg,
    ⟨(Set.ncard_le_ncard (t := {ridAt o W K h x}) fun r v => v.elim fun _ v => ((s.marks ..).1 v).2).trans (by rw [Set.ncard_singleton]; exact hG.2.2),
      (Set.ncard_le_ncard (t := ∅) fun r v => ?_).trans (by simp)⟩, fun i mi => s.opened hG (fun l v => ⟨_, congrArg Said.word (if_pos v)⟩) (fun l v => if_neg v) rfl mi⟩
  · rw [s.start]
    refine (ran_then o r).trans ((ran_then o (ran_each o (v := w') fun k => ?_)).trans ((ran_then o (ran_each o fun _ => ran_openBy ..)).trans rfl))
    dsimp only [w']; split_ifs with v
    swap; · rfl
    rw [ran_map, ran_mapM (v := fun l => markAt (inner (oldTable o K')) 0 .view k l th) _ fun l ml => ?_]
    have ml' : l ∈ (G.members 0).erase k := everyone_born (G := G) ▸ (mem_sort _).1 ml
    have e := true_keys' (K := K) ok (sub v) l
    rw [names_up, if_pos ml', true_ct (sub v) ml', (true_key ok (sub v) ml').1] at e
    refine (ran_then o (ran_look ..)).trans ((ran_then o (ran_look ..)).trans ((ran_look ..).trans (congrArg (fun y => ((o (.inl (.inr (.keyed y (.mark .view k l th)))) : Mark), z.w)) ?_)))
    rw [s.keys, show sentTo (born G) _ l k = _ from true_ct (mem_of_mem_erase ml') (mem_erase.2 ⟨(ne_of_mem_erase ml').symm, sub v⟩), show sentTo (born G) _ k l = _ from true_ct (sub v) ml']
    rw [show peek (made W o h x k l).1 = _ from pk .., show peek (made W o h x l k).1 = _ from pk ..]; exact e
  · obtain ⟨_, _, _, v⟩ := v
    exact nomatch ((s.marks ..).1 v).1
end MoulinMajority.Adaptive.Sealed.Keys.Witness
