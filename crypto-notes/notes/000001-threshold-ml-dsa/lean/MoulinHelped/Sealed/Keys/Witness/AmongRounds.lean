import MoulinHelped.Sealed.Keys.Witness.Among
/-! # The network among some of the machines: replies, rounds and the first two rounds -/
noncomputable section
namespace MoulinHelped.Sealed.Keys.Seen
open Classical Finset Function Common Common.Threshold
open Common.Hop (eval eval_bind eval_pure eval_map eval_call eval_each eval_via eval_ask eval_ret)
open MoulinMajority
open MoulinHelped.Sessions (types pairOf Need Mac Memory Out Batch Phase hear send)
open MoulinHelped.Sealed.Seen (wants needsAt markAt dueAt tagsAt Stand On lookup_zip under_under)
variable {G : Setup} {α β : Type} {W : Wire G} {o : Tables G} {dec : Bytes → Inner G} {s s' : Finset (Party G)} {th th' rid : Dig} {d p : ℕ}
  {w : Party G → Said G} {b b' : Party G → Message G} {y y' : Party G → Party G → Mac} {c c' : Config (layered W)} {t : Task G} {M : Task G → Dig → Prop}

theorem Went.ite {y : Party G → Said G} {d} (h : Went s y d c c') : Went s (fun i => if i ∈ s then y i else {}) d c c' :=
  ⟨h.clear, h.desk, fun i r => (h.ages i r).trans (congrArg (· ++ _) (ite_congr rfl (fun u => by rw [if_pos u]) fun _ => rfl)), h.old,
    fun i u => by rw [if_pos u]; exact h.new i u, fun i run x z l m => (h.only _ _ _ _ _ m).imp_right fun u => ⟨u.1, by rw [if_pos u.1]; exact u.2⟩⟩
variable (o dec s th d w b y) in
/-- The words w of the parties of s carry the messages b and the tags y, and the others say nothing. -/
def Carry : Prop := ∀ j, if j ∈ s then (if d = 1 then (∃ u v, (w j).word = .deal (b j) u v) ∧ y j = 0 else ∃ hs m sd,
    (w j).word = .sealed ((others s j).map fun k => markAt (inner o) 0 .view j k th, hs,
      under (o (.inl (.inr (.cover .view (dueAt (inner o) 0 .view th s j) th j)))) (List.replicate 48 0 ++ m)) ∧ dec m = ({ b j with seeds := fun _ => none }, sd, y j))
  else (w j).word = .nothing ∧ b j = {} ∧ y j = 0
theorem Carry.sum (h : Carry o dec s th d w b y) (hd : d ≠ 1) {i} (hi : i ∈ s) : sumIn s w i = dueAt (inner o) 0 .view th s i := by
  refine congrArg total (List.map_congr_left fun j m => ?_)
  have m' := mem_erase.1 ((mem_sort _).1 m)
  obtain ⟨_, _, _, e, -⟩ := (if_neg hd).mp ((if_pos m'.2).mp (h j))
  simp only [e]
  rw [lookup_zip (l := others s j) _ ((mem_sort _).2 (mem_erase.2 ⟨m'.1.symm, hi⟩))]; rfl
theorem Carry.opened (h : Carry o dec s th d w b y) (c : Config (layered W)) (j) :
    ∃ sd sd', ran o (openIn W dec s (th, w) j) c = (({ b j with seeds := sd }, sd', y j), c) := by
  by_cases hj : j ∈ s
  · by_cases hd : d = 1
    · obtain ⟨⟨u, v, e⟩, e'⟩ := (if_pos hd).mp ((if_pos hj).mp (h j))
      exact ⟨(b j).seeds, fun _ => none, by simp only [openIn, e, e']; rfl⟩
    · obtain ⟨hs, m, sd, e, e'⟩ := (if_neg hd).mp ((if_pos hj).mp (h j))
      refine ⟨fun _ => none, sd, ?_⟩
      unfold openIn
      dsimp only; rw [e]; dsimp only
      rw [h.sum hd hj]
      refine Eq.trans (b := (let m' := under (o (.inl (.inr (.cover .view (dueAt (inner o) 0 .view th s j) th j)))) (under _ (List.replicate 48 0 ++ m))
        if m'.take 48 = List.replicate 48 0 then dec (m'.drop 48) else ({}, fun _ => none, 0), c)) rfl ?_
      rw [under_under]; simp [e']
  · obtain ⟨e, e₁, e₂⟩ := (if_neg hj).mp (h j)
    exact ⟨fun _ => none, fun _ => none, by simp only [openIn, e, e₁, e₂]; rfl⟩
theorem reply_marked (h : Carry o dec s th d w b y) (t : Task G) (sp : Bool) (c : Config (layered W)) (aux : List ℕ) : ∃ (sum : Party G → Option Mark) (list : Party G → Dig),
    (∀ i, list i = o (.inl (.inr (.hash (.part (handedTo t sp b i) (fun j => y j i) (sum i)))))) ∧
    (∀ i ∈ s, sum i = if d = 1 then none else some (dueAt (inner o) 0 .view th s i)) ∧
    ran o (replyOn W dec t s sp (th, w) aux) c = ((o (.inl (.inr (.hash (.view th (marked aux (joint t s sp b)) (only s list))))),
      fun i => .layer (.reply (marked aux (joint t s sp b)) (handedTo t sp b i) (fun j => y j i) (sum i) list)), c) := by
  choose sd sd' op using h.opened c
  refine ⟨fun i => if (w i).word matches .sealed _ then some (sumIn s w i) else none, _, fun _ => rfl, fun i hi => ?_, ?_⟩
  · by_cases hd : d = 1
    · obtain ⟨⟨u, v, e⟩, -⟩ := (if_pos hd).mp ((if_pos hi).mp (h i)); simp only [e, hd, if_true]; rfl
    · obtain ⟨_, _, _, e, -⟩ := (if_neg hd).mp ((if_pos hi).mp (h i))
      rw [if_neg hd, ← h.sum hd hi]; exact if_pos (by rw [e])
  · unfold replyOn
    rw [ran_then o (ran_each o op), ran_then o (ran_each o (v := fun i => _) fun i => rfl)]; rfl
theorem reply_ran (h : Carry o dec s th d w b y) (t : Task G) (sp : Bool) (c : Config (layered W)) : ∃ (sum : Party G → Option Mark) (list : Party G → Dig),
    (∀ i, list i = o (.inl (.inr (.hash (.part (handedTo t sp b i) (fun j => y j i) (sum i)))))) ∧
    (∀ i ∈ s, sum i = if d = 1 then none else some (dueAt (inner o) 0 .view th s i)) ∧
    ran o (replyOn W dec t s sp (th, w)) c = ((o (.inl (.inr (.hash (.view th (joint t s sp b) (only s list))))),
      fun i => .layer (.reply (joint t s sp b) (handedTo t sp b i) (fun j => y j i) (sum i) list)), c) := reply_marked h t sp c []
theorem take_on {g i ar} {a : Seat G} {r handed tags sum list} (h : ∀ S key K, a.proc.t ≠ .batch S key K) (l : a.proc.live = true) (v : a.proc.waits = true) :
    eval g (a.take i W ar (.layer (.reply r handed tags sum list))) = eval g (a.reply i W r handed tags sum list) := by
  unfold Seat.take; dsimp only; rw [if_neg (by cases e : a.proc.t <;> simp_all)]; exact congrArg _ (if_pos ⟨l, v⟩)
theorem answers (f : Flat o) (hW : W.Undoes dec) (hw : ∀ x, wideOf (o (.inr (.wide x))) = 0) (h : Tidy M c)
    (nb : ∀ S key K, t ≠ .batch S key K) (hM : M t rid) {a : Party G → Seat G}
    (ha : ∀ i ∈ s', (c.state i).2.procs p = some (a i) ∧ Stand t rid th d (a i).proc ∧ (a i).proc.waits) {r : Broadcast G}
    {handed : Party G → Bool → Party G → Vals} {tags : Party G → Party G → Mac} {sum : Party G → Option Mark} {list : Party G → Dig}
    (hl : ∀ i, list i = o (.inl (.inr (.hash (.part (handed i) (tags i) (sum i))))))
    (hsum : ∀ i ∈ s', sum i = if d = 1 then none else some (dueAt (inner o) 0 .view th (tagging t d) i))
    (e' : th' = o (.inl (.inr (.hash (.view th r (only (tagging t d) list)))))) {m : Party G → Memory G} {z : Party G → Option (KeyInfo × Vals)}
    (step : ∀ i ∈ s', eval (needsAt (inner o) i (bare G i) rid th th') (replied i t (a i).proc.memory (a i).share rid 0 r (handed i) (tags i)) =
      ((.sent (b' i), y' i), m i, z i) ∧ (m i).batch.isSome ∧ Narrow (b' i)) (out : ∀ j ∉ s', b' j = {} ∧ y' j = 0) :
    ∃ w' c', ∃ (a' : Party G → Seat G) (zz : Party G → Option (Record G)), ran o (toEach W s' fun i => .give p (.layer (.reply r (handed i) (tags i) (sum i) list))) c = (w', c') ∧
      Tidy M c' ∧ (s' = tagging t (d + 1) → Carry o dec s' th' (d + 1) w' b' y') ∧ Went s' w' (fun i => { (c.state i).2 with
        records := (c.state i).2.records ++ (zz i).toList, procs := update (c.state i).2.procs p (some (a' i)) }) c c' ∧ (∀ i ∉ s', w' i = {}) ∧
      ∀ i ∈ s', (w' i).mark = some (t, rid, (a i).proc.age) ∧ (w' i).stored = (z i).map (·.1) ∧ (zz i).map (fun x => (x.1, x.2.1)) = z i ∧
        (a' i).share = (a i).share ∧ (a' i).proc.memory = m i ∧ (a' i).proc.age = (a i).proc.age + 1 ∧ (¬ Ends t i (d + 1) → Stand t rid th' (d + 1) (a' i).proc) := by
  have e := fun i (u : i ∈ s') => eval_reply_on (W := W) (ha i u).2.1 (list := list) (hl i) (hsum i u) hw e' (step i u).1 (step i u).2.1
  choose! hs' l hl' e using e
  have nx (i) (u : i ∈ s') (n) := (ha i u).2.1.next th' r n (step i u).2.1
  obtain ⟨c', r', went⟩ := ran_toEach (x := fun i => .give p (.layer (.reply r (handed i) (tags i) (sum i) list))) f h.clear fun i u =>
    give_at (h.armed i) (ha i u).1 ((take_on ((ha i u).2.1.task ▸ nb) (ha i u).2.1.live (ha i u).2.2).trans (e i u)) ((nx i u 0).depth.trans_ne (Nat.succ_ne_zero _))
  refine ⟨_, c', _, _, r', h.went went (fun i u m v => by cases v; dsimp only; rw [(ha i u).2.1.task, (ha i u).2.1.rid]; exact hM) fun i u =>
      ⟨h.armed i, fun x v => (List.mem_append.1 v).imp_right fun v => by rw [Option.mem_toList.1 v]; rfl⟩, fun hs j => ?_, went.ite, fun i u => if_neg u, fun i u => ?_⟩
  · subst hs
    split_ifs with u v
    · exact absurd v (by have := (ha j u).2.1.pos; omega)
    · exact ⟨hs' j, _, _, by simp only [if_pos u]; rfl, hW _ _ _ ({ b' j with seeds := fun _ => none }, _, _) (step j u).2.2 rfl⟩
    · exact ⟨congrArg Said.word (if_neg u), out j u⟩
  · rw [if_pos u]
    refine ⟨by rw [(ha i u).2.1.task, (ha i u).2.1.rid], by cases z i <;> rfl, by cases z i <;> rfl, rfl, rfl, rfl, fun v => ?_⟩
    have := nx i u ((a i).proc.age + 1)
    exact ⟨this.task, this.rid, rfl, hl' i u v, this.depth, this.pos⟩

/-- Process p of each party of t stands on the hash x.1 after d replies with a memory that meets P and the share v, and has sent b with tags
for E. The machines hold the shares R, and their last answers named the keys Z. -/
structure Now (o : Tables G) (dec : Bytes → Inner G) (p : ℕ) (t : Task G) (rid : Dig) (d : ℕ) (M : Task G → Dig → Prop) (P : Party G → Memory G → Prop) (v : Party G → Vals) (b : Party G → Message G) (E : Party G → Finset (Party G))
    (R : Party G → List (KeyInfo × Vals)) (Z : Party G → Option KeyInfo) (c : Config (layered W)) (x : Dig × (Party G → Said G)) : Prop where
  tidy : Tidy M c
  seat : ∀ i ∈ everyone t, ¬ Ends t i d → ∃ a, (c.state i).2.procs p = some a ∧ Stand t rid x.1 d a.proc ∧ P i a.proc.memory ∧ a.share = v i ∧ a.proc.age = d
  carry : Carry o dec (everyone t) x.1 d x.2 b (tagsAt (inner o) 0 x.1 E b)
  recs : ∀ i, (c.state i).2.records.map (fun z => (z.1, z.2.1)) = R i
  free : ∀ i q, p < q → (c.state i).2.procs q = none
  line : ∀ i r, (ages c.log i r).Nodup ∧ ∀ k ∈ ages c.log i r, (r = 0 ∨ r = rid) ∧ (r = rid → k < d)
  said : ∀ i, (x.2 i).stored = Z i ∧ (i ∈ everyone t → (x.2 i).mark = some (t, rid, d - 1))
theorem went_line {y d'} (h : Went s y d' c c') (hy : ∀ i ∈ s, (y i).mark = some (t, rid, d))
    (l : ∀ i r, (ages c.log i r).Nodup ∧ ∀ k ∈ ages c.log i r, (r = 0 ∨ r = rid) ∧ (r = rid → k < d)) (i r) :
    (ages c'.log i r).Nodup ∧ ∀ k ∈ ages c'.log i r, (r = 0 ∨ r = rid) ∧ (r = rid → k < d + 1) := by
  have up : ∀ k ∈ ages c.log i r, (r = 0 ∨ r = rid) ∧ (r = rid → k < d + 1) := fun k m => ⟨((l i r).2 k m).1, fun u => (((l i r).2 k m).2 u).trans (Nat.lt_succ_self _)⟩
  rw [h.ages]
  split_ifs with u
  · rw [adds, hy i u]
    by_cases v : rid = r
    · subst v
      simp only [Option.filter_some, decide_true, if_true, Option.map_some, Option.toList_some, List.singleton_append, List.nodup_cons, List.mem_cons]
      exact ⟨⟨fun m => (((l i rid).2 _ m).2 rfl).false, (l i rid).1⟩, fun k m => m.elim (fun e => ⟨.inr trivial, fun _ => by omega⟩) fun m => by simpa using up k m⟩
    · simp only [Option.filter_some, v, decide_false, Bool.false_eq_true, if_false, Option.map_none, Option.toList_none, List.nil_append]; exact ⟨(l i r).1, up⟩
  · exact ⟨(l i r).1, up⟩
theorem round_on (f : Flat o) (hW : W.Undoes dec) (hw : ∀ x, wideOf (o (.inr (.wide x))) = 0) (nb : ∀ S key K, t ≠ .batch S key K) (hM : M t rid)
    (h₀ : tagging t d = everyone t) (h₁ : tagging t (d + 1) = everyone t) (going : ∀ i, ¬ Ends t i d) {P P' : Party G → Memory G → Prop} {v : Party G → Vals}
    {E E' : Party G → Finset (Party G)} {R Z x} (h : Now o dec p t rid d M P v b E R Z c x) (sp : Bool)
    {z : Party G → Option (KeyInfo × Vals)} (step : ∀ i ∈ everyone t, ∀ m, P i m → ({ t := t, source := (0, 0), nonce := 0, memory := m } : Proc G).waits ∧ ∃ m', (∀ th',
      eval (needsAt (inner o) i (bare G i) rid x.1 th') (replied i t m (v i) rid 0 (joint t (everyone t) sp b) (handedTo t sp b i) fun j => tagsAt (inner o) 0 x.1 E b j i) =
        ((.sent (b' i), tagsAt (inner o) 0 th' E' b' i), m', z i)) ∧ m'.batch.isSome ∧ Narrow (b' i) ∧ P' i m')
    (out : ∀ j ∉ everyone t, b' j = {} ∧ E' j = ∅ ∧ z j = none) :
    ∃ x' c', ran o (roundOn W dec p t sp x) c = (x', c') ∧
      Now o dec p t rid (d + 1) M P' v b' E' (fun j => R j ++ (z j).toList) (fun j => (z j).map (·.1)) c' x' := by
  obtain ⟨sum, list, hl, hsum, r₁⟩ := reply_ran h.carry t sp c
  have : Nonempty (Memory G) := ⟨{}⟩
  have : Nonempty (Seat G) := ⟨⟨{ t := t, source := (0, 0), nonce := 0 }, fun _ => none, 0, 0⟩⟩
  choose! a ha st pm sh ag using fun i u => h.seat i u (going i)
  choose! wt m e hb slim pm' using fun i u => step i u _ (pm i u)
  obtain ⟨w', c', a', zz, r₂, tidy, car, went, off, fin⟩ := answers (b' := b') (z := z) (m := m) (y' := tagsAt (inner o) 0 _ E' b') f hW hw h.tidy nb hM
    (fun i u => ⟨ha i u, st i u, wt i u⟩) hl (by rw [h₀]; exact hsum) (by rw [h₀]) (fun i u => ⟨by rw [sh i u]; exact e i u _, hb i u, slim i u⟩)
    fun j u => ⟨(out j u).1, if_neg (by rw [(out j u).2.1]; exact notMem_empty _)⟩
  refine ⟨(_, w'), c', (ran_then o r₁).trans ((ran_then o r₂).trans rfl), tidy, fun i u v => ⟨a' i, by rw [went.desk, if_pos u]; exact update_self .., (fin i u).2.2.2.2.2.2 v,
    (fin i u).2.2.2.2.1 ▸ pm' i u, (fin i u).2.2.2.1.trans (sh i u), by rw [(fin i u).2.2.2.2.2.1, ag i u]⟩, car h₁.symm, fun i => ?_, fun i q u => ?_,
    went_line went (fun i u => by rw [(fin i u).1, ag i u]) h.line, fun i => ⟨?_, fun u => by rw [(fin i u).1, ag i u]; rfl⟩⟩
  · rw [went.desk]; split_ifs with u
    · rw [List.map_append, h.recs, ← (fin i u).2.2.1]; cases zz i <;> rfl
    · rw [h.recs, (out i u).2.2]; exact (List.append_nil _).symm
  · rw [went.desk]; split_ifs; exacts [(update_of_ne u.ne' ..).trans (h.free i q u), h.free i q u]
  · by_cases u : i ∈ everyone t; exacts [(fin i u).2.1, by dsimp only; rw [off i u, (out i u).2.2]; rfl]

attribute [local irreducible] Plan.party Task.plan
theorem meet_on (f : Flat o) (h : Tidy M c) (ok : t.Ok) (nb : ∀ S key K, t ≠ .batch S key K) (hM : M t rid) (name : ∀ u, o (.inl (.inr (.hash (.rid t u)))) = rid)
    {T : Table G} (hT : ∀ q a b, o (.inl (.inr (.streams (o (.inl (.inr (.keyed 0 (.run rid q))))) a b))) = T a b) {R : Party G → List (KeyInfo × Vals)} {v : Party G → Vals}
    (recs : ∀ i, (c.state i).2.records.map (fun z => (z.1, z.2.1)) = R i) (free : ∀ i q, p ≤ q → (c.state i).2.procs q = none)
    (line : ∀ i r, (ages c.log i r).Nodup ∧ ∀ k ∈ ages c.log i r, (r = 0 ∨ r = rid) ∧ (r = rid → k < 0))
    (hv : ∀ i ∈ everyone t, ∃ κ, (c.state i).2.holds i t = some (v i, κ)) {x : Party G → Outgoing G (PartyState G)}
    {k : Party G → Broadcast G → (Party G → Vals) → PreCommit G (PrepResult G)}
    (first : ∀ j, ∃ K₀, t.plan.party t j = .send {} K₀ ∧ K₀ {} 0 = .send (x j) (k j)) :
    ∃ x' c', ran o (meetOn W p t) c = (x', c') ∧ Now o dec p t rid 1 M (fun j m => m = { batch := some (Sealed.Seen.dealt t T j (x j) (k j)) }) v
      (fun j => if j ∈ everyone t then (x j).body ⟨fun i => (T j i, T i j), 0, 0⟩ else {}) (fun _ => ∅) R (fun _ => none) c' x' := by
  choose! κ hv using hv
  choose K₀ e e' using first
  let u (i : Party G) : Dig := wishes o i (.old (κ i) (.nonce (0, 0)))
  let l (i : Party G) := (mates i t).sort (· ≤ ·)
  let a₀ (i : Party G) : Seat G := ⟨{ t := t, source := (0, 0), nonce := u i }, κ i, v i, fun j => (((l i).zip ((l i).map fun _ => ct₀)).lookup j).getD 0⟩
  obtain ⟨c₁, r₁, w₁⟩ := ran_toEach (x := fun _ => .start p t (0, 0)) (y := fun i => { word := .nonce (u i), cts := (l i).map fun _ => ct₀ })
    (d := fun i => { (c.state i).2 with procs := update (c.state i).2.procs p (some (a₀ i)) }) f h.clear fun i hi => by
      simp only [stepAt, Desk.step, hv i hi]
      rw [if_pos ⟨free i p le_rfl, ok, hi⟩, eval_bind, eval_bind, Sealed.Seen.eval_mapM, eval_pure]; rfl
  have t₁ := h.went w₁ (fun _ _ => nofun) fun i _ => ⟨h.armed i, fun _ => .inl⟩
  let y₁ (i : Party G) : Said G := if i ∈ everyone t then { word := .nonce (u i), cts := (l i).map fun _ => ct₀ } else {}
  let u' (i : Party G) : Dig := match (y₁ i).word with | .nonce u => u | _ => 0
  let ct (i j : Party G) : Ct := (((l j).zip (y₁ j).cts).lookup i).getD 0
  let list (i : Party G) : Dig := o (.inr (.cts (only (mates i t) (ct i))))
  let th : Dig := o (.inl (.inr (.hash (.view rid {} (only (everyone t) list)))))
  let b (i : Party G) : Seat G := { a₀ i with
    proc := { (a₀ i).proc with rid := rid, th := th, first := th, memory := { batch := some (Sealed.Seen.dealt t T i (x i) (k i)) } }
    ring := fun j => if j ∈ mates i t then some (if i < j then (t, (a₀ i).sent j, ct i j) else (t, ct i j, (a₀ i).sent j)) else κ i j }
  have gr (i) (hi : i ∈ everyone t) : eval (wishes o i) ((a₀ i).take i W [] (.greet u' (ct i) list)) =
      some (.deal ((x i).body ⟨fun j => (T i j, T j i), 0, 0⟩) [] [], b i, none) := by
    obtain ⟨q₁, q₂⟩ := eval_dealt (needsAt (inner o) i (bare G i) rid th th) (T := T) (fun j => ⟨hT _ _ _, hT _ _ _⟩) (e i) (e' i)
    have x₁ : eval (α := Dig) (wishes o i) (old (κ i) (want (.hash (.rid t (only (everyone t) u'))))) = rid := name _
    have x₂ : eval (α := Dig) (wishes o i) (old (κ i) (want (.hash (.view rid {} (only (everyone t) list))))) = th := rfl
    unfold Seat.take; dsimp only
    rw [if_pos ⟨rfl, rfl, by cases t <;> simp_all⟩, Seat.greet, eval_bind, if_neg fun w => w.elim (· rfl) (· (by simp only [u', y₁, if_pos hi]; rfl)), eval_bind, x₁,
      eval_bind, x₂, eval_bind, eval_via, needs_eq, eval_pure]
    erw [q₁, q₂]; rfl
  have at₁ (i) (hi : i ∈ everyone t) : (c₁.state i).2.procs p = some (a₀ i) := by rw [w₁.desk, if_pos hi]; exact update_self ..
  let y₂ (i : Party G) : Said G := { word := .deal ((x i).body ⟨fun j => (T i j, T j i), 0, 0⟩) [] [], mark := some (t, rid, 0) }
  obtain ⟨c₂, r₂, w₂⟩ := ran_toEach (x := fun i => .give p (.greet u' (ct i) list)) (y := y₂) f t₁.clear fun i hi => give_at (t₁.armed i) (at₁ i hi) (gr i hi) one_ne_zero
  have rc₁ (i) : (c₁.state i).2.records = (c.state i).2.records := by rw [w₁.desk]; split_ifs <;> rfl
  have ag₁ (i r) : ages c₁.log i r = ages c.log i r := by rw [w₁.ages]; split_ifs <;> rfl
  refine ⟨(th, fun i => if i ∈ everyone t then y₂ i else {}), c₂, ?_, t₁.went w₂ (fun i _ m v => by cases v; exact hM) fun i _ => ⟨t₁.armed i, fun z m => .inl (by simpa using m)⟩,
    fun i hi _ => ⟨_, by rw [w₂.desk, if_pos hi]; exact update_self .., ⟨rfl, rfl, rfl, rfl, rfl, one_ne_zero⟩, rfl, rfl, rfl⟩, fun j => ?_, fun i => ?_, fun i q hq => ?_,
    went_line (d := 0) w₂ (fun _ _ => rfl) (by simpa only [ag₁] using line), fun i => ⟨by dsimp only; split_ifs <;> rfl, fun hi => by dsimp only; rw [if_pos hi]⟩⟩
  · exact (ran_then o r₁).trans ((ran_then o (ran_each o (v := list) fun i => rfl)).trans ((ran_then o (a := rid) (c' := c₁)
      (by exact congrArg (fun y : Dig => (y, c₁)) (name _))).trans ((ran_then o (a := th) (c' := c₁) rfl).trans ((ran_then o r₂).trans rfl))))
  · have z : tagsAt (inner o) 0 th (fun _ => ∅) (fun j => if j ∈ everyone t then (x j).body ⟨fun i => (T j i, T i j), 0, 0⟩ else {}) j = 0 := if_neg (notMem_empty _)
    split_ifs with hj v
    exacts [⟨⟨[], [], by simp only [if_pos hj, y₂]⟩, z⟩, (v rfl).elim, ⟨by simp only [if_neg hj], rfl, z⟩]
  · rw [w₂.desk, ← recs, ← rc₁]; split_ifs <;> simp
  · have : (c₁.state i).2.procs q = none := by rw [w₁.desk]; split_ifs; exacts [(update_of_ne hq.ne' ..).trans (free i q hq.le), free i q hq.le]
    rw [w₂.desk]; split_ifs; exacts [(update_of_ne hq.ne' ..).trans this, this]
end MoulinHelped.Sealed.Keys.Seen
