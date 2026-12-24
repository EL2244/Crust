import MoulinMajority.Sealed.Adaptive.Keys.Witness.Third
/-! # A changed ciphertext, and the later fall of its sender -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.Keys.Witness
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure)
open MoulinMajority.Adaptive.Sessions hiding Given
open MoulinMajority.Sealed.Seen (dueAt)
open MoulinMajority.Sealed.Keys.Seen (wishes inner)
variable {G : Setup} {o : Tables G} {W : Gear G} {dec : Bytes → Inner G} {K : Party G × Party G → Dig} {h x : Party G → Dig} {i j k : Party G} {z : Both W} {m : Short}

/-- After a round in which all members step once, the log stays tidy. -/
theorem Tidy.third {M rid q r z'} {w : Party G → MoulinMajority.Sealed.Keys.Said (Old G)} {a : Party G → Seat G} {S} (t : Tidy M rid 1 z) (hM : M (born G) rid)
    (went : Went S r (fun i => (w i).up) (fun i => ((z.held i).1, { (z.held i).2 with procs := update (z.held i).2.procs q (some (a i)) })) z z')
    (e : ∀ i ∈ S, (w i).mark = some (born₀ G, rid, 1) ∧ (w i).stored = none) : Tidy M rid 2 z' :=
  t.went went one_le_two (fun i c _ v => by simp only [MoulinMajority.Sealed.Keys.Said.up, (e i c).1] at v; cases v; exact ⟨hM, rfl, one_lt_two⟩)
    fun i c => ⟨t.armed i, [], (List.append_nil _).symm, by simp only [MoulinMajority.Sealed.Keys.Said.up, (e i c).2]; rfl⟩
variable (o W K h x i j m) in
def changedCts (a b : Party G) : Ct := if a = i ∧ b = j then (encaps W (publicKeys W x i) m).1 else trueCts o W K h x a b
variable (o W dec K h x i j m) in
/-- The state after round 3, where each party holds keys of its own. -/
structure After (K' : Party G → Party G × Party G → Dig) (th : Dig) (w : Party G → MoulinMajority.Sealed.Keys.Said (Old G)) (z : Both W) : Prop where
  run : ran o (changing W dec i j m) (opening W K h x) = ((firstWords o W (born₀ G) (firstStores W K h x), th, fun k => (w k).up), z.w)
  tidy : Tidy (Only o W K h x) (ridAt o W K h x) 2 z
  clean : ∀ k, ¬ z.w.log.Corrupt k
  store : ∀ k, (z.held k).1 = laterStores o W K h x k
  keys : ∀ k ∈ G.members 0, ∀ l, keyAt o W k (laterStores o W K h x k) l (upRing (names o W K h x (changedCts o W K h x i j m k) k) l) = K' k (pairOf k l)
  seat : ∀ k ∈ G.members 0, ∃ v u, ∃ a : MoulinMajority.Sealed.Keys.Seat (Old G), Seals o dec (K' k) th k (w k) ((third k).body v) u ∧ (z.held k).2.procs 0 = some a.up ∧
    a.ring = names o W K h x (changedCts o W K h x i j m k) k ∧ Thirded k v a.proc.memory ∧ MoulinMajority.Sealed.Seen.Stand (born₀ G) (ridAt o W K h x) th 2 a.proc
theorem changed_run (hG : Ready G) (hW : Undoes W dec) : ∃ K' th w z, After o W dec K h x i j m K' th w z := by
  obtain ⟨z₁, r₁, t₁, c₁, h₁, s₁⟩ := start_born (o := o) (W := W) (K := K) (h := h) (x := x) (M := Only o W K h x) (rid := ridAt o W K h x) hG tidy_opening
    (fun _ => ⟨rfl, rfl, fun _ _ => rfl⟩) fun _ => rfl
  choose K' hK using fun k => own_keys (fun l => keyAt o W k (laterStores o W K h x k) l (upRing (names o W K h x (changedCts o W K h x i j m k) k) l)) k
  obtain ⟨y, z₂, r₂, -, t₂, c₂, h₂, now⟩ := greet_born (dec := dec) (K₁ := K) t₁ h₁ s₁ (changedCts o W K h x i j m) fun k _ => hK k
  obtain ⟨th, r, w, z₃, a, -, r₃, r₄, went, -, fin⟩ := third_run (q := 0) hG hW now t₂.taken t₂.armed subset_rfl (fun _ _ => rfl) (K' := K') (fun k _ => (h₂ k).1 ▸ hK k) fun _ v => v
  have t₃ := t₂.third ⟨rfl, rfl⟩ went fun k c => ⟨(fin k c).2.1, (fin k c).2.2.1⟩
  have clean (k) : ¬ z₃.w.log.Corrupt k := fun u => nomatch (((c₁.trans (c₂.trans went.calmly)).2 k).1.1 u)
  refine ⟨K', th, w, z₃, ran_of_runs ((runs_then o r₁).trans ((runs_then o (a := publicKeys W x i) (z' := z₁) ?_).trans ((runs_then o r₂).trans
    ((runs_then o ((runs_then o r₃).trans ((runs_then o r₄).trans rfl))).trans rfl)))) t₃.taken clean, t₃, clean, fun k => ?_, fun k _ => hK k, fun k c => ?_⟩
  · have : eval o ((model W).answer (.ideal none i) z₁.w) = (some (z₁.w.shared i), z₁.w) := by rw [Model.answer, if_pos nofun]; rfl
    unfold runs
    rw [show (Prog.ask (.ideal none i) fun k => .ret (k.getD []) : Net W Bytes).serve (acting W) z₁.d = .ask (.ideal none i) fun k => .ret (k.getD [], z₁.d) from rfl, ran_ask, this, c₁.1]
    rfl
  · rw [went.held]; split_ifs <;> exact (h₂ k).1
  · have c' : k ∈ everyone (born G) := everyone_born ▸ c
    refine ⟨_, _, a k, (fin k c').1, ?_, (fin k c').2.2.2⟩
    rw [went.held, if_pos c']; exact update_self 0 _ (z₂.held k).2.procs
section
variable {K' th w} (s : After o W dec K h x i j m K' th w z) (ok : Unfailing W o h x) (mi : i ∈ G.members 0) (mj : j ∈ (G.members 0).erase i)
include s mi
include ok in
theorem After.same (mk : k ∈ (G.members 0).erase i) (ne : k ≠ j) : K' k (pairOf k i) = K' i (pairOf k i) := by
  have ki := ne_of_mem_erase mk
  have mi' : i ∈ (G.members 0).erase k := mem_erase.2 ⟨ki.symm, mi⟩
  have := true_key (K := K) ok mi mk
  rw [← s.keys k (mem_of_mem_erase mk), swap, ← s.keys i mi, names_up, names_up, if_pos mi', if_pos mk, changedCts, changedCts, if_neg fun v => ki v.1, if_neg fun v => ne v.2,
    true_ct mi mk, true_ct (mem_of_mem_erase mk) mi', named_swap ki, this.1, this.2]
include mj
theorem After.held : let c := encaps W (publicKeys W x i) m; let e := named i j (made W o h x i j).1 c.1
    K' i (pairOf j i) = joined (o (.inr (.half (List.ofFn (made W o h x i j).2) (W.input i j e)))) (o (.inr (.half (List.ofFn (decaps W (x i) c.1)) (W.input j i e)))) := by
  rw [swap, ← s.keys i mi, names_up, if_pos mj, changedCts, if_pos ⟨rfl, rfl⟩]; exact key_named mi mj _
include ok
theorem After.true : let y := made W o h x i j; let y' := made W o h x j i; let e := named i j y.1 y'.1
    K' j (pairOf j i) = joined (o (.inr (.half (List.ofFn y.2) (W.input i j e)))) (o (.inr (.half (List.ofFn y'.2) (W.input j i e)))) := by
  have ji := ne_of_mem_erase mj
  have mi' : i ∈ (G.members 0).erase j := mem_erase.2 ⟨ji.symm, mi⟩
  rw [← s.keys j (mem_of_mem_erase mj), names_up, if_pos mi', changedCts, if_neg fun v => ji v.1, true_ct (mem_of_mem_erase mj) mi', named_swap ji]
  exact (true_key ok mi mj).2
omit mj in
theorem After.tag (mk : k ∈ others (everyone (born G)) i) : tagIn (everyone (born G)) (fun k => (w k).up) i k = o (.inl (.inr (.keyed (K' k (pairOf k i)) (.mark .view k i th)))) ∧
    (k ≠ j → K' k (pairOf k i) = K' i (pairOf k i)) := by
  have mk' : k ∈ (G.members 0).erase i := everyone_born (G := G) ▸ (mem_sort _).1 mk
  obtain ⟨_, _, _, e, -⟩ := s.seat k (mem_of_mem_erase mk')
  exact ⟨e.tag rfl (everyone_born ▸ mem_erase.2 ⟨(ne_of_mem_erase mk').symm, mi⟩), s.same ok mi mk'⟩
end
theorem bears_one (hG : Ready G) (mj : j ∈ G.members 0) : G.Bears {j} := fun ρ => by
  by_cases u : j ∈ G.members ρ
  · obtain rfl : ρ = 0 := (mem_filter.1 u).2.symm.trans (mem_filter.1 mj).2
    have := (sizes hG).1
    exact (card_le_card inter_subset_right).trans (by rw [card_singleton, Setup.f]; omega)
  · rw [inter_singleton_of_notMem u]; exact Nat.zero_le _
theorem fallen_none {w : Log (layered W)} (c : ∀ k, ¬ w.Corrupt k) : fallen w = ∅ := eq_empty_of_forall_notMem fun k u => c k (mem_fallen.1 u)
theorem fallen_one {z' : Both W} (c : ∀ k, ¬ z.w.log.Corrupt k) (f : Fell (· = j) z z') : fallen z'.w.log = {j} := by ext k; simp [mem_fallen, f.corrupt, c]
theorem bears_none : G.Bears ∅ := fun _ => by simp
/-- The reply that the network forms from any words. -/
theorem reply_any (t S sp y change) : ∃ (th : Dig) (r : Broadcast G) (part : Party G → _) (tags : Party G → _) (list : _), runs o (replyOn W dec t S sp y change) z =
    ((th, fun i => .layer (.reply r (part i) (tags i) (if (y.2 i).word matches .sealed _ then some (sumIn S y.2 i) else none) list)), z) := by
  unfold replyOn openAll
  exact ⟨_, _, _, _, _, by rw [runs_then o (runs_each o fun j => runs_openBy ..), runs_then o (runs_each o (v := fun i => _) fun i => rfl)]; rfl⟩
/-- A process drops its run on a sum of tags that is not due. -/
theorem drop_at {a : MoulinMajority.Sealed.Keys.Seat (Old G)} {s d p rid th n} (hK : ∀ j, keyAt o W i s j (upRing a.ring j) = K (pairOf i j)) (ar : d.armed = []) (ha : d.procs p = some a.up)
    (st : MoulinMajority.Sealed.Seen.Stand (born₀ G) rid th n a.proc) (deep : n ≠ 1) (wt : a.proc.waits) (calm : ¬ MoulinMajority.Sealed.commits a.proc.memory) {r part tags sum list}
    (ne : sum ≠ dueAt (inner (oldTable o K)) 0 .view th (everyone (born G)) i) : let y := stepAt W o (s, d) i (.inr (.give p (.layer (.reply r part tags (some sum) list))))
    y.1.word = .nothing ∧ ∃ b ∈ y.2.2.procs p, ¬ b.proc.live := by
  have tk : a.take i (W.down ∅) [] (.layer (.reply (r.down ∅) part tags (some sum) list)) = a.reply i (W.down ∅) (r.down ∅) part tags (some sum) list := by
    unfold MoulinMajority.Sealed.Keys.Seat.take; dsimp only
    rw [if_neg (by rw [st.task]; nofun)]; exact if_pos ⟨st.live, wt⟩
  have ev : eval (wishes (oldTable o K) i) (a.reply i (W.down ∅) (r.down ∅) part tags (some sum) list) = some (.nothing, { a with proc.live := false }, none) := by
    unfold MoulinMajority.Sealed.Keys.Seat.reply
    have no : eval (α := Bool) (wishes (oldTable o K) i) (MoulinMajority.Sealed.Keys.old a.ring (MoulinMajority.Sealed.want (.due a.proc.th
        (MoulinMajority.Sealed.Keys.tagging a.proc.t a.proc.depth) sum))) = false := by
      rw [st.task, st.th, tag_born]
      exact (MoulinMajority.Sealed.Seen.wants_due MoulinMajority.Sealed.Keys.Seen.keyed_bare ..).trans (decide_eq_false ne)
    rw [eval_bind]
    refine (apply_ite (Hop.eval _) ..).trans (ite_eq_iff'.2 ⟨fun _ => rfl, fun _ => ?_⟩)
    dsimp only
    rw [if_neg (st.depth.trans_ne deep), eval_bind, Option.elim_some, no, if_pos nofun]; rfl
  have := give_at (x := .layer (.reply (r.down ∅) part tags (some sum) list)) hK (fun v => (calm v).elim) ar ha (tk ▸ uses_reply a id ..) ((congrArg _ tk).trans ev)
    (st.depth.trans_ne st.pos)
  intro y
  rw [show y = _ from this]
  exact ⟨rfl, _, update_self .., nofun⟩
theorem input_ne {W : Gear G} {a b a' b' : Party G} {e e' : Handle G} (u : W.input a b e = W.input a' b' e') : a = a' ∧ b = b' ∧ e.from a b = e'.from a' b' := by
  obtain ⟨u, v⟩ := List.append_inj' u (List.length_ofFn.trans List.length_ofFn.symm)
  obtain ⟨u, -⟩ := List.append_inj' u rfl
  obtain ⟨u, -⟩ := List.append_inj' u (List.length_ofFn.trans List.length_ofFn.symm)
  have := W.apart u
  exact ⟨congrArg (·.2.1) this, congrArg (·.2.2) this, List.ofFn_injective v⟩
/-- A half reads whether its input is y, a view tag shows the first byte of its key, and the stream under a seal shows the first byte of its sum. -/
def telling (o : Tables G) (y : Bytes) : Tables G
  | .inr (.half _ y') => fun _ => if y' = y then 1 else 0
  | .inl (.inr (.keyed k (.mark ..))) => fun _ => k 0
  | .inl (.inr (.cover _ v ..)) => fun _ => v 0
  | z => o z
theorem near_telling (y) : Varies o (telling o y) := fun z => by
  rcases z with (_ | _ | ⟨_, _ | _ | _⟩ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _) | _ | _ | _ | _ <;> first | exact .inl rfl | exact .inr rfl
theorem changed : Changed := by
  intro G hG W dec o K h x m i mi j mj c hW ok hc
  have ji := ne_of_mem_erase mj
  have mj' : j ∈ others (everyone (born G)) i := (mem_sort _).2 (everyone_born ▸ mj)
  refine ⟨?_, fun ne => ?_⟩
  · obtain ⟨K', th, w, z, s⟩ := changed_run (o := o) (K := K) (h := h) (x := x) (i := i) (j := j) (m := m) hG hW
    have f := fell_one s.tidy.taken (s.clean j)
    obtain ⟨v, u, a, sl, pa, -, tm, -⟩ := s.seat i mi
    have st := (s.tidy.taken.stands (s.clean j)).symm ▸ s.store j
    refine ⟨_, z.w, mem_of_ran o s.run, fallen_none s.clean, (s.tidy.ends hG (fallen_none s.clean ▸ bears_none)).1, fun k mk => ?_, _, (z.fell j).w,
      mem_of_ran o ((ran_then o (ran_fall o (s.clean j))).trans ((ran_then o (ran_look ..)).trans ((ran_then o (ran_look ..)).trans ((ran_then o (ran_look ..)).trans
        ((ran_map ..).trans (by rw [ran_openBy]; rfl)))))), fallen_one s.clean f,
      ((s.tidy.fell f).ends hG (fallen_one s.clean f ▸ bears_one hG (mem_of_mem_erase mj))).1, ?_⟩
    · obtain ⟨_, _, _, ⟨_, _, _, e, -⟩, -⟩ := s.seat k mk
      simp only [MoulinMajority.Sealed.Keys.Said.up, e]; rfl
    refine (fun e => ⟨sl.open e, (sl.opens e).symm ▸ tm.sent ((congrArg (·.2.procs 0) (s.tidy.taken.stands (s.clean i))).trans pa)⟩) ?_
    refine congrArg total (List.map_congr_left fun k mk => ?_)
    by_cases e : k = j
    · subst e
      have sd : (z.w.state k).1.2.seed = x k ∧ (z.w.state k).1.2.pk = publicKeys W x := by rw [st, laterStores, startedAll]; split_ifs <;> exact ⟨rfl, rfl⟩
      rw [update_self, s.held mi mj, hc, ← ok, sd.1, sd.2, show sentTo (born G) _ k i = _ from true_ct (mem_of_mem_erase mj) (mem_erase.2 ⟨ji.symm, mi⟩)]
    · rw [update_of_ne e, (s.tag ok mi mk).1, (s.tag ok mi mk).2 e]
  · let e := named i j (made W o h x i j).1 c.1
    let o' := telling o (W.input j i e)
    obtain ⟨K', th, w, z, s⟩ := changed_run (o := o') (K := K) (h := h) (x := x) (i := i) (j := j) (m := m) hG hW
    obtain ⟨v, u, a, sl, pa, rg, ⟨b, tm, -, hd, wt⟩, sd⟩ := s.seat i mi
    have apart : sumIn (everyone (born G)) (fun k => (w k).up) i 0 ≠
        total ((others (everyone (born G)) i).map fun k => o' (.inl (.inr (.keyed (K' i (pairOf k i)) (.mark .view k i th))))) 0 := by
      refine total_apart (sort_nodup ..) mj' (fun k mk e => by rw [(s.tag ok mi mk).1, (s.tag ok mi mk).2 e]) ?_
      rw [(s.tag ok mi mj').1, s.true ok mi mj, s.held mi mj]
      have a₁ {e'} : W.input i j e' ≠ W.input j i e := fun v => ji (input_ne v).1.symm
      have a₂ : W.input j i (named i j (made W o h x i j).1 (made W o h x j i).1) ≠ W.input j i e := fun v =>
        ne ((from_named ji ..).2.symm.trans ((input_ne v).2.2.symm.trans (from_named ji ..).2))
      show (if _ then 1 else 0 : Fin 256) ^^^ (if _ then 1 else 0) ≠ (if _ then 1 else 0) ^^^ (if _ then 1 else 0)
      rw [if_neg a₁, if_neg (by exact a₂), if_neg a₁, if_pos (by rfl)]; decide
    refine ⟨o', near_telling _, _, z.w, mem_of_ran o' s.run, sl.shut (fun _ => rfl) apart, ?_⟩
    obtain ⟨th', r, part, tags, list, r₁⟩ := reply_any (o := o') (dec := dec) (z := z) (born G) (everyone (born G)) false (th, fun k => (w k).up) fun _ v => v
    obtain ⟨z', r₂, went⟩ := runs_toEach (o := o') (s := everyone (born G)) (x := fun k => .give 0 (.layer (.reply r (part k) (tags k)
      (if (w k).up.word matches .sealed _ then some (sumIn (everyone (born G)) (fun k => (w k).up) k) else none) list))) (y := fun k => if k ∈ everyone (born G) then _ else {}) s.tidy.taken
      (fun k c => Prod.ext (if_pos c).symm rfl) fun k c => if_neg c
    have clean (k) : ¬ z'.w.log.Corrupt k := (went.corrupt k).not.2 (s.clean k)
    have mi' := everyone_born ▸ mi
    obtain ⟨_, _, _, word, -⟩ := sl
    have word' : (w i).up.word = .sealed _ := congrArg MoulinMajority.Sealed.Word.up word
    have := drop_at (o := o') (s := (z.held i).1) (by rw [s.store, rg]; exact s.keys i mi) (s.tidy.armed i) pa sd (by decide) (by simp [MoulinMajority.Sealed.Proc.waits, tm, wt])
      (by simp [MoulinMajority.Sealed.commits, tm, hd, third]) (r := r) (part := part i) (tags := tags i) (list := list) fun v => apart (congrFun v 0)
    refine ⟨_, z'.w, mem_of_ran o' (ran_of_runs (plain s.tidy.taken s.clean ▸ (runs_then o' r₁).trans ((runs_then o' r₂).trans (runs_pure o' (th', _) z'))) went.taken clean), ?_, ?_⟩
    · dsimp only
      rw [if_pos mi', if_pos (by rw [word'])]; erw [this.1]
    · rw [went.taken.stands (clean i), went.held, if_pos mi', if_pos (by rw [word'])]; exact this.2
end MoulinMajority.Adaptive.Sealed.Keys.Witness
