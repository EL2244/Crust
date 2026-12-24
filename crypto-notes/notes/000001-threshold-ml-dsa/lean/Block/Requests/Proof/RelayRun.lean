import Block.Requests.Proof.RelayMoves
import Block.Controls.Proof.Often
/-! # A request with a list of attempts delivers a signature -/
noncomputable section
namespace Block.Requests.Relay
open Common Common.Threshold Common.Channels Moulin Finset Classical Function Middle
open Controls hiding law Must Mix Yields At May begun next law_bind law_go yields_go yields_round yields_vow yields_name yields_look yields_plain
  mix_round Fresh law_ideal yields_mk Cfg keygen sign round vow go name move relay request caps com Net mix_keygen mix_sign start at_start wins
  game_eq party mem_notes signed_of delivers Delivers yields_pick vowed vowed_facts sent_sum trial passes_pos toss law_coin mix_toss
open MoulinUnaided hiding Slot
open IdealSigner (Oracle)
open MoulinTracked.Signer (Kit Slot row noise lines18)
set_option linter.unusedSectionVars false
variable [kit : Kit] [NeZero kit.m]
open scoped ENNReal

variable {g : Table} {c : Cfg} {cmds notes} {w : ℕ → Option Order} {z : Prep × Pair} {B : Board rounds'} {s : Pair} {x : Keying} {m : Machine}
  {k : Key} {msg : Bytes} {α : Type}
theorem mine {p : Place} (h : p.task.S = {0, 1}) (h' : rounds.watchers p ⊆ {0, 1}) : Mine (up p) := ⟨h, h'⟩
theorem mix_keygen (A : At c [] [] (.init, w) ((.empty, s), .init _)) :
    Mix g (law₀ s) keygen c fun x o c' => o = some (key g s x, dqOf 0 (conv x).1) ∧ ∃ B z, Fresh B 16 ∧ Before s 0 z ∧
      At c' [(0, .keygen pair (.inl (.keygen 0)))] (if Stores true true g s x then [(0, .key (key g s x))] else []) (keyed true true g s x, w) (z, B) := by
  have own (L) : Mine (up (place 0 gen L)) := mine rfl Subset.rfl
  refine (yields_name A 0 _).mix fun _ A => Mix.must ((mix_round (a := place 0 gen []) (j := 0) A (.inl nofun fun _ _ _ _ _ e => by cases e) (own _)
    (fun _ _ => ⟨rfl, rfl, rfl, fun _ => id⟩) rfl rfl (start₀ _)).mono ?_)
  rintro x - _ _ ⟨rfl, B, z, F, K, A⟩
  have e₁ : (Field.load.of 0 + Field.conv.of (conv x)) .load = 0 := by
    rw [Pi.add_apply, Field.of_self, show Field.conv.of (conv x) .load = 0 from Pi.single_eq_of_ne (by decide) _, add_zero]
  have e₂ : (Field.load.of 0 + Field.conv.of (conv x)) .conv = conv x := by rw [Field.of_zero, zero_add, Field.of_self]
  simp only [Option.elim_some, e₁, e₂]
  refine (yields_round A .inr (own _) F rfl (aside_pure (k₁ holds₀ ..))).bind ?_
  rintro _ ⟨B, F, A⟩
  simp only [Field.of_self, ungroup_group (n := 4) (m := 12) le_rfl]
  refine (yields_vow A (own _) F rfl rfl (k₂ holds₀ ..) (k₃ _)).bind ?_
  rintro _ ⟨B, p, F, A⟩
  refine (yields_round A .inr (own _) (F.mono (j' := 4) (by decide)) rfl (aside_pure (k₄ holds₀ _ _ p))).bind ?_
  rintro _ ⟨B, F, A⟩
  simp only [Field.of_self, ungroup_group (n := 7) (m := 21) le_rfl, leftInverse_invFun slotsAt_injective _]
  refine (yields_vow A (own _) F rfl rfl (k₅ holds₀ ..) (k₃ _)).bind ?_
  rintro _ ⟨B, p, F, A⟩
  have last := (congrArg (RunOn (edit true true) g 0 wideActs · z B) (km_step ..)).trans (k₆ B z p)
  rw [zero_add] at last
  refine (yields_go (x := .inr (.inl _)) A .inr (aside_pure last)).bind fun _ A => .pure ⟨rfl, _, z, F.mono (by decide), K, ?_⟩
  split_ifs at A ⊢ <;> exact A

abbrev cmdJ : Command τ' := .other (.inl (.coin 2 0))
theorem mix_toss (A : At c cmds notes (m, w) (z, B)) (R : Before s 0 z) (H : Holder m 0 0 k x 0) (new : ∀ t, (4, t) ∉ cmds) :
    Mix g (unif kit.Pub) toss c fun κ o c' => o = some κ ∧
      ∃ z', @Ready _ ⟨κ⟩ s 0 z' ∧ At c' ((4, cmdJ) :: cmds) ((4, .token ()) :: notes) (m, w) (z', B) := by
  obtain ⟨b, s'⟩ := z
  obtain rfl : s' = s := R.key
  obtain ⟨n, e, -⟩ := H.stored
  refine (yields_go (x := .inl cmdJ) A (.inl new nofun) (aside_pure (o := none) (l := [.token ()]) (m' := m) (z' := (b.join 2, s')) (B' := B)
    (by simp only [Machine.step, Machine.start, e, Option.isSome_some, if_true]; exact run_enter good0.hon _))).mix fun c A => ?_
  have t : (b.join 2).Tosses caps 2 := ⟨Set.mem_insert .., by rw [show (b.join 2).coins = [] from R.coins]; rfl,
    by rw [show (b.join 2).coins = [] from R.coins]; exact one_pos⟩
  refine Mix.must ?_
  rw [Mix, law_coin A t]
  refine (Mixes.map _).mono ?_
  rintro κ - _ rfl
  refine (yields_mk _).mono ?_
  rintro _ rfl
  exact ⟨((b.join 2).toss 2 κ, s'), @Ready.mk _ ⟨κ⟩ _ _ _ rfl R.count (R.named 2 two_pos) (R.drawn 2 two_pos) (fun i n => R.fetched i 2 n two_pos)
    (by simp only [Prep.toss, show (b.join 2).coins = [] from R.coins]; rfl), A.shared' _⟩

/-! ## One round of the request -/
theorem played_via {β : Type} (q : Prog Oracle Oracle.Answer β) (f : β → Result') (y) :
    played g (q.via (fun z => .ask (.inl (.inl z)) .ret) >>= f) y = (fixed g q).bind fun a => played g (f a) y := by
  induction q with
  | ret a => exact (PMF.pure_bind a fun a => played g (f a) y).symm
  | draw d k ih => exact (congrArg d.bind (funext ih)).trans (PMF.bind_bind ..).symm
  | ask z k ih => exact ih _
theorem played_act (y : Act rounds' rounds'.V F) (f : y.Ans → Result') :
    played g (call (R := Two _ (Act.Ans rounds')) (.inr y) >>= f) (z, B) = played g (f (B.act bad 0 y).1) (z, (B.act bad 0 y).2) := by
  refine (fixed_bind' ..).trans ((congrArg (PMF.bind · _) (show _ = PMF.pure ((B.act bad 0 y).1, z, (B.act bad 0 y).2) from
    congrArg PMF.pure (if_neg good0.hon))).trans (PMF.pure_bind ..))
theorem sends_flat (l : List Slot) {acts : Slot → List (Act rounds Val F)} {snd : Slot → Option (Place × Val)}
    (h : ∀ a, sends ((acts a).map (a, ·)) = (snd a).toList.map (a, ·)) :
    sends (l.flatMap fun a => (acts a).map (a, ·)) = l.filterMap fun a => (snd a).map (a, ·) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, sends, List.filterMap_append, ← sends, ← sends, h, ih, List.filterMap_cons]; cases snd a <;> rfl
theorem lookup_sent (l : List Slot) (snd : Slot → Option (Place × Val)) (a) :
    (l.filterMap fun a => (snd a).map (a, ·)).lookup a = if a ∈ l then snd a else none := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    rw [List.filterMap_cons]
    by_cases e : a = b
    · subst e; cases h : snd a <;> simp [h] at ih ⊢; simpa [h] using ih
    · cases snd b <;> simp [List.lookup_cons, ih, e, beq_false_of_ne e]
theorem yields_list [Drew] {y o f nt m' j} {acts : Slot → List (Act rounds Val F)} (snd : Slot → Option (Place × Val)) (A : At c cmds notes (m, w) (z, B))
    (M : May cmds 2 y) (e : step 0 2 (m, w) y = Requests.round 0 2 (m, w) o f nt) (F : Fresh B j) (rk : j = 41 + o.view.length)
    (t : fixed g (turns (fun a m => caught (m.step 0 (run 2 a) (f a))) o.list m) = .pure (o.list.flatMap fun a => (acts a).map (a, ·), m'))
    (h : ∀ a, sends ((acts a).map (a, ·)) = (snd a).toList.map (a, ·)) (task : ∀ a, ∀ p ∈ snd a, p.1.task = bat 0 0 k)
    {a₀ : Slot} (some : a₀ ∈ o.list ∧ (snd a₀).isSome) : Yields g (round 2 y) c (.some (0, 0, fun a => if a ∈ o.list then ((snd a).map (·.2)).getD 0 else 0))
      fun c' => ∃ B', Fresh B' (j + 1) ∧ At c' (begun cmds 2 y) (nt.map (2, ·) ++ notes) (m', update w 2 o) (z, B') := by
  obtain ⟨p, hp, mine, rp⟩ : ∃ p, placeOf o (o.list.filterMap fun a => (snd a).map (a, ·)) = .some p ∧ Mine p ∧ rank' p.1 = j := by
    cases hl : o.list.filterMap fun a => (snd a).map (a, ·) with
    | nil => have := lookup_sent o.list snd a₀; rw [hl, if_pos some.1] at this; rw [← this] at some; exact nomatch some.2
    | cons b l =>
      obtain ⟨a, -, ha⟩ := List.mem_filterMap.1 (hl ▸ List.mem_cons_self : b ∈ _)
      obtain ⟨p, hp, rfl⟩ := Option.map_eq_some_iff.1 ha
      exact ⟨_, rfl, ⟨show p.1.task.S = _ by rw [task a p hp]; rfl, by simp [task a p hp, Task.receivers]⟩, rk.symm⟩
  have v : (fun a => (((sends (o.list.flatMap fun a => (acts a).map (a, ·))).lookup a).map (·.2)).getD 0) =
      fun a => if a ∈ o.list then ((snd a).map (·.2)).getD 0 else 0 := funext fun a => by rw [sends_flat _ h, lookup_sent]; split_ifs <;> rfl
  rw [← sends_flat _ h] at hp
  rw [← v]
  cases hf : follows (o.list.flatMap fun a => (acts a).map (a, ·)) with
  | none =>
    refine yields_round (o := none) A M mine F rp ?_
    rw [e, Requests.round, played_via, t, PMF.pure_bind]; simp only [hp, hf, pure_bind]; exact played_act ..
  | some n =>
    refine yields_round (o := none) (B₀ := (B.act bad 0 (.follow n)).2) A M mine F rp ?_
    rw [e, Requests.round, played_via, t, PMF.pure_bind]; simp only [hp, hf]; exact (played_act ..).trans (played_act ..)
theorem run_ne {a b : Slot} (h : b ≠ a) : run 2 (some b) ≠ run 2 (some a) := fun e =>
  h (Fin.ext (by simp only [run] at e; omega))
theorem set_ne {M : Machine} {a b : Slot} (h : b ≠ a) (y) : (M.set (run 2 (some a)) y).runs (run 2 (some b)) = M.runs (run 2 (some b)) :=
  update_of_ne (run_ne h) ..
attribute [local irreducible] pick in
theorem yields_pick {b} : Yields g (OptionT.mk ((Core.pickOn call k msg (unpack (wOf g k b 0))).via fun z =>
    call (Move.oracle (S := lists caps) z)) : Net _) c (pickOf g k b msg) (· = c) := by
  rw [unpack_w]
  exact yields_plain fun _ _ _ => noDraw_pickOf (V := Oracle.Answer) (hash := (call <| Oracle.hash ·)) (fun _ _ => trivial) _ _ _
theorem map_none_of {α β : Type} {x : Option β} {f f' : α → β} (h : x = Option.map f none) : x = Option.map f' none := h
abbrev cmdB [Drew] : Command τ' := .other (.inl (.batch 2 0 {0, 1} Drew.κ))
attribute [local irreducible] pickOf in
theorem mix_sign [Drew] {χ l} {e : Slot} (nd : l.Nodup) (h0 : e ∈ l) (A : At c cmds notes (m, w) (z, B)) (F : Fresh B 16) (R : Ready s 0 z) (I : Idle m 0)
    (H : Holder m 0 0 k x 0) (hK : x.M = authOf s χ) (new : ∀ n t, 0 < n → n < 4 → (n, t) ∉ cmds) :
    Mix g (Batch.law Drew.κ) (sign Drew.κ k (dqOf 0 (conv x).1) msg l e) c fun b o c' => ∀ p, pickOf g k (focus b e) msg = some p →
      o = some (wOf g k b e, sumOf true (authOf s χ) 0 (focus b e) x 0 p.c) ∧ ∃ y z,
        At c' ((2, .sign (request k msg l)) :: (1, cmdB) :: cmds) ((2, .release []) :: notes) y z := by
  obtain ⟨r, s'⟩ := z
  obtain rfl : s' = s := R.key
  have own (L) : Mine (up ⟨2, bat 0 0 k, none, L⟩) := mine rfl (empty_subset _)
  refine (yields_name A 2 _).mix fun _ A => Mix.must ((mix_round (a := ⟨2, bat 0 0 k, none, []⟩) (j := 32) (x := .inl cmdB) (y := .inl (cmd₂ 0 0))
    (m' := fun b => batchAt k b m (run 1 none) []) (Q := fun _ _ => True) (v := fun b => Field.load.of (x.M + 0 + 0 - b.M) + Field.dw.of (dwOf g k b)) A
    (.inl (fun t => new 1 t one_pos (by decide)) fun _ _ _ _ _ e => by cases e) (own _) (F.mono (by decide)) rfl rfl ?_).mono ?_)
  · obtain ⟨n, e, -⟩ := H.stored
    have nm : r.name Controls.caps bad 2 (bat 0 0 k) named0 = _ := R.name good0 two_pos
    have d (β : Batch) (u) : deliver bad (bat 0 0 k) named0 ⟨0, β.total row, 0, fun a => (β.tries a).e⟩ u 0 = raw β := by
      rw [deliver_lead good0 rfl]; simp only [deliver, Task.receivers, Option.elim]; split_ifs <;> rfl
    simp only [Machine.step, Machine.start, e, Option.elim]
    refine mixes_fetch ?_ (nm ▸ R.drawn) rfl (fun _ _ _ => trivial) fun β _ u z => ?_
    · erw [nm]; simpa [Prep.may, Task.S, good0.hon] using R.fetched 0 false
    · erw [d]; exact c₀ _ _ H
  rintro b - _ _ ⟨rfl, B, z, F, -, A⟩
  set K := authOf s' χ
  have e₁ : (Field.load.of (x.M + 0 + 0 - b.M) + Field.dw.of (dwOf g k b)) .load = loadOf K 0 b := by
    rw [Pi.add_apply, Field.of_self, show Field.dw.of (dwOf g k b) .load = 0 from Pi.single_eq_of_ne (by decide) _, loadOf, ← hK, lie_zero]; abel
  have e₂ : (Field.load.of (x.M + 0 + 0 - b.M) + Field.dw.of (dwOf g k b)) .dw = dwOf g k b := by
    rw [Pi.add_apply, Field.of_self, show Field.load.of _ .dw = 0 from Pi.single_eq_of_ne (by decide) _, zero_add]
  simp only [Option.elim_some, e₁, e₂]
  refine (yields_vow A (own _) F rfl rfl ((c₁ ..).trans (by rw [loadCheck_true])) (c₂ _)).bind ?_
  rintro _ ⟨B, p, F, A⟩
  refine (yields_go (x := .inr (.inl .go)) A .inr (aside_pure (c₃ z B p))).bind fun _ A => ?_
  cases hp : pickOf g k (focus b e) msg with
  | none => exact fun _ _ => nofun
  | some p₀ =>
  let P (a : Slot) := pickOf g k (focus b a) msg
  let sp (a : Slot) (L : List In) : Place := ⟨2, bat 0 0 k, some (a, msg), L ++ [yL g k K 0 b]⟩
  have arm : Armed g k K b x (loadedAt g k K b m (run 1 none)) := ⟨by simp [loadedAt], got_2 (m := m), ⟨(H.m1 (cov := true) (chk := true) (β := b) two_pos).stored⟩⟩
  obtain ⟨m₁, t₁, arm, q₁, -⟩ := turns_pure (g := g) (step := fun a m => caught (m.step 0 (run 2 a) (.inl (.sign ⟨⟨k, Controls.com 0⟩, {0, 1}, msg, .attempt 2 a⟩))))
    (I := Armed g k K b x) (pre := fun a m => (2, a) ∉ m.spent) (post := fun a m => m.runs (run 2 a) = some (.online 2 a msg none [])) l nd
    (fun a _ m i q => ⟨_, a₀ i q, ⟨i.loaded, i.got, ⟨i.holder.stored⟩⟩, set_runs .., fun b e =>
      ⟨fun h u => u.elim (fun u => e (Prod.mk.inj u).2) h, (set_ne e _).trans⟩⟩) _ arm fun a _ => by simp [loadedAt, m1, fetched, Machine.set, I.spent]
  refine (yields_list (k := k) (y := .inl (.sign (request k msg l))) (o := ⟨2, l, nd, msg, []⟩) (nt := [.release []])
    (f := fun a => .inl (.sign ⟨⟨k, Controls.com 0⟩, {0, 1}, msg, .attempt 2 a⟩)) (fun a => some (sp a [], Field.W.of (wOf g k b a))) A (.inl (fun t => by simpa [begun] using new 2 t two_pos (by decide))
    fun _ _ _ _ _ e => by cases e; rfl) (dif_pos ⟨nd, fun a _ => by simp [loadedAt, m1, fetched, Machine.set, I.spent]⟩) (F.mono (j' := 41) (by decide)) rfl t₁
    (fun _ => rfl) (fun _ _ e => by cases e; rfl) ⟨h0, rfl⟩).bind ?_
  rintro _ ⟨B, F, A⟩
  obtain ⟨m₂, t₂, arm, q₂, -⟩ := turns_pure (g := g) (step := fun a m => caught (m.step 0 (run 2 a) (.inr (.W ((if a ∈ l then Field.W.of (wOf g k b a) else 0) .W)))))
    (I := Armed g k K b x) (post := fun a m => m.runs (run 2 a) = (P a).map fun p : Pick => .online 2 a msg (some p) [.W (wOf g k b a)])
    (acts := fun a => (P a).toList.map fun p => .send (sp a [.W (wOf g k b a)]).at (Field.v.of (vOf K 0 (focus b a) p.c))) l nd
    (fun a ha m i q => ⟨m.set (run 2 a) ((P a).map fun p : Pick => .online 2 a msg (some p) [.W (wOf g k b a)]), by
      rw [if_pos ha, Field.of_self, a₁ i q]; dsimp only [P]; cases pickOf g k (focus b a) msg <;> rfl, i.set .., set_runs ..,
      fun b e => ⟨(set_ne e _).trans, (set_ne e _).trans⟩⟩) _ arm q₁
  let S₂ (a : Slot) : Option (Place × Val) := (P a).map fun p : Pick => (sp a [.W (wOf g k b a)], Field.v.of (vOf K 0 (focus b a) p.c))
  let S₃ (a : Slot) : Option (Place × Val) := (P a).map fun p : Pick => (sp a [.v (vOf K 0 (focus b a) p.c), .W (wOf g k b a)],
    Field.masked.of (tryCheck K 0 (focus b a) p.c - (b.tries a).Δ.2.1))
  let Z (a : Slot) (p : Pick) : Place × Val := (sp a [.sum (tryCheck K 0 (focus b a) p.c - (b.tries a).Δ.2.1), .v (vOf K 0 (focus b a) p.c), .W (wOf g k b a)],
    Field.z.of (embed ((nonce (b.tries a)).1 + scale p.c (modq x.wide.1 + modq (dqOf 0 (conv x).1) + modq (dqOf 0 (conv x).1))) +
      coverOf true K 0 (focus b a) p.c))
  have task (f : Pick → Place × Val) (h : ∀ p, (f p).1.task = bat 0 0 k) (a) : ∀ p ∈ (P a).map f, p.1.task = bat 0 0 k := fun _ e => by
    obtain ⟨p, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact h p
  refine (yields_list (k := k) S₂ (o := ⟨2, l, nd, msg, [_]⟩) (nt := []) A .inr (by simp only [step, update_self]; rfl) F rfl t₂
    (fun a => by dsimp only [S₂]; cases P a <;> rfl) (fun a => task _ (fun _ => rfl) a) ⟨h0, by simp [S₂, P, hp]⟩).bind ?_
  rintro _ ⟨B, F, A⟩
  obtain ⟨m₃, t₃, arm, q₃, -⟩ := turns_pure (g := g)
    (step := fun a m => caught (m.step 0 (run 2 a) (.inr (.v ((if a ∈ l then ((S₂ a).map (·.2)).getD 0 else 0 : Val) .v)))))
    (pre := fun a m => m.runs (run 2 a) = (P a).map fun p : Pick => .online 2 a msg (some p) [.W (wOf g k b a)])
    (I := Armed g k K b x) (post := fun a m => m.runs (run 2 a) = (P a).map fun p : Pick => .online 2 a msg (some p) [.v (vOf K 0 (focus b a) p.c), .W (wOf g k b a)])
    (acts := fun a => (S₃ a).toList.map fun y => .send y.1.at y.2) l nd (fun a ha m i q => by
      dsimp only [S₂, S₃] at q ⊢
      cases h : P a <;> rw [h] at q
      · exact ⟨m, a_none q, i, map_none_of q, fun _ _ => ⟨id, id⟩⟩
      · simp only [if_pos ha, Option.map_some, Option.getD_some, Field.of_self]
        exact ⟨_, a₂ i q, i.set .., set_runs .., fun b e => ⟨(set_ne e _).trans, (set_ne e _).trans⟩⟩) _ arm q₂
  refine (yields_list (k := k) S₃ (o := ⟨2, l, nd, msg, [_, _]⟩) (nt := []) A .inr (by simp only [step, update_self]; rfl) F rfl t₃
    (fun a => by dsimp only [S₃]; cases P a <;> rfl) (fun a => task _ (fun _ => rfl) a) ⟨h0, by simp [S₃, P, hp]⟩).bind ?_
  rintro _ ⟨B, F, A⟩
  obtain ⟨m₄, t₄, -⟩ := turns_pure (g := g)
    (step := fun a m => caught (m.step 0 (run 2 a) (.inr (.sum ((if a ∈ l then ((S₃ a).map (·.2)).getD 0 else 0 : Val) .masked)))))
    (pre := fun a m => m.runs (run 2 a) = (P a).map fun p : Pick => .online 2 a msg (some p) [.v (vOf K 0 (focus b a) p.c), .W (wOf g k b a)])
    (I := Armed g k K b x) (post := fun _ _ => True) (acts := fun a => ((P a).map (Z a)).toList.map fun y => .send y.1.at y.2) l nd (fun a ha m i q => by
      dsimp only [S₃] at q ⊢
      cases h : P a <;> rw [h] at q
      · exact ⟨m, a_none q, i, trivial, fun _ _ => ⟨id, id⟩⟩
      · simp only [if_pos ha, Option.map_some, Option.getD_some, Field.of_self]
        exact ⟨_, a₃ i q, i.set .., trivial, fun b e => ⟨(set_ne e _).trans, id⟩⟩) _ arm q₃
  refine (yields_list (k := k) (fun a => (P a).map (Z a)) (o := ⟨2, l, nd, msg, [_, _, _]⟩) (nt := []) A .inr (by simp only [step, update_self]; rfl)
    F rfl t₄ (fun a => by cases P a <;> rfl) (fun a => task _ (fun _ => rfl) a) ⟨h0, by simp [P, hp]⟩).bind ?_
  rintro _ ⟨B, F, A⟩
  simp only [if_pos h0, P, hp, Option.map, Option.getD, Field.of_self, Z]
  refine Yields.bind (a := p₀) (hp ▸ yields_pick (b := focus b e)) ?_
  rintro _ rfl
  exact Must.pure fun p' e => by cases e; exact ⟨rfl, _, _, A⟩

/-! ## The game -/
def start (s : Pair) : Cfg := ⟨⟨(), ({1, 3} : Finset ℕ).toList.map .corrupt⟩, fun _ => (.init, fun _ => none), (.empty, s), .init _⟩
theorem at_start (s) : At (start s) [] [] (.init, fun _ => none) ((.empty, s), .init _) :=
  ⟨funext fun i => by simp [start, Log.Corrupt, bad], fun _ _ _ => by simp [start, Log.Started], fun _ _ _ => by simp [start, Log.Noted], nofun, rfl, rfl⟩
theorem game_eq {β : Type} (p : Net α) (out : Option α → β) (win : Goal (lists caps) β) :
    fixed g ((model' caps).game {1, 3} win fun _ => out <$> p.run) True =
      mean Stock.key fun s => mean (law g p (start s)) fun r => fixed g (win (out r.1) r.2) True := by
  rw [← mean_ind_true]
  refine (mean_bind ..).trans (mean_congr _ fun s _ => ?_)
  refine (congrArg (mean · _) (fixed_bind' g _ _)).trans ((mean_bind ..).trans ?_)
  show mean (fixed g ((out <$> p.run).serve _ (start s))) _ = _
  rw [serve_map, fixed_map, mean_map]
  exact mean_congr _ fun r _ => mean_ind_true _
theorem party {w : Log (lists caps)} {j : ℕ} {P : ℕ → Prop} : w.Party j P ↔ P j := ⟨fun ⟨_, e, p⟩ => e ▸ p, fun p => ⟨j, rfl, p⟩⟩
theorem mem_notes {w : Log (lists caps)} {i n y} : y ∈ w.notes i n ↔ w.Noted i n y := by
  rw [Log.notes, List.mem_flatMap]
  constructor
  · rintro ⟨_ | _, h, m⟩
    · dsimp only at m; split_ifs at m with e
      · obtain ⟨rfl, rfl⟩ := e; exact ⟨_, _, _, h, m⟩
      · cases m
    · cases m
  · rintro ⟨x, o, n, h, m⟩; exact ⟨_, h, by simpa using m⟩
theorem signed_of {w : Log (lists caps)} {p : Session τ'} {r : Request τ'} {σ} (h : ∀ y, y ∈ w.notes p.i p.run ↔ y = .signature σ)
    (ok : Hop.eval g ((lists caps).verify () r.share.key r.msg σ)) : NoDraw (w.signed p r) ∧ Hop.eval g (w.signed p r) := by
  unfold Log.signed
  refine ⟨Hop.noDraw_bind (eval_mapM (g := g) _ fun y m => ?_).1 fun _ => Hop.noDraw_pure _, ?_⟩
  · obtain rfl := (h y).1 m; exact fun _ _ _ _ _ => trivial
  · rw [Hop.eval_bind, (eval_mapM _ fun y m => by obtain rfl := (h y).1 m; exact fun _ _ _ _ _ => trivial).2]
    exact ⟨_, List.mem_map.2 ⟨_, (h _).2 rfl, rfl⟩, ok⟩
attribute [local irreducible] pick in
theorem trial_at (msg a) (E : Trial → Prop) : fixed g (E <$> trial msg a) True = mean Stock.key fun s => mean (law₀ s) fun x =>
    mean law₁ fun x' => mean (unif kit.Pub) fun κ => mean (Batch.law κ) fun b => ind (E (tr g msg s x x' (focus b a))) := by
  rw [← mean_ind_true, fixed_map, mean_map]
  refine (mean_bind ..).trans (mean_congr _ fun s _ => (mean_bind ..).trans (mean_congr _ fun x _ => (mean_bind ..).trans
    (mean_congr _ fun x' _ => (mean_bind ..).trans (mean_congr _ fun κ _ => (mean_bind ..).trans (mean_congr _ fun b _ => ?_)))))
  have n : NoDraw (Core.pickOn call (key g s x) msg (phase ((A0 g x).app (nonce (b.tries a)).1 + (nonce (b.tries a)).2)) : Prog Oracle Oracle.Answer _) :=
    fun _ _ _ => noDraw_pickOf (V := Oracle.Answer) (hash := (call <| Oracle.hash ·)) (fun _ _ => trivial) _ _ _
  refine (congrArg (mean · _) ((fixed_bind' g (Core.pickOn call (key g s x) msg _) _).trans (congrArg (PMF.bind · _) (Hop.fixed_eval g n)))).trans ?_
  rw [PMF.pure_bind]; exact mean_pure ..
open Witness in
attribute [local irreducible] pick ranked sampleInBall take Moulin.Witness.answer in
theorem passes_pos (K : Lined) (msg a) : 0 < passes msg a := by
  refine ENNReal.toReal_pos ?_ (PMF.apply_ne_top _ _)
  rw [Env.law_random]
  refine mem_lazy (g := table) (fun z => by cases z <;> exact mem_unif _) ?_ _ nofun
  let u : Coin := (fun i => if i = 11 then ⟨2585452528077, by decide⟩ else ⟨2 ^ 46 - 1, by decide⟩, fun _ => false)
  let b : Batch := ⟨0, 0, fun _ => ⟨0, noise u, 0, 0, 0, 0⟩⟩
  obtain ⟨κ, β, hβ⟩ := K.zero
  have hb : b ∈ (Batch.law κ).support := by
    refine mem_bind (β, fun _ => (u, 0)) (mem_unif _) (mem_bind 0 (mem_each fun _ => zero_dither _ _) (mem_bind 0 (mem_unif _) ?_))
    simp only [hβ]; exact mem_pure _
  have h₁ : keying0 ∈ law₁.support := by
    have := zero_keying
    simp only [Keying.law, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at this ⊢
    obtain ⟨w, hw, M, -, r⟩ := this
    exact ⟨w, hw, M, mem_unif _, r⟩
  have n : nonce (b.tries 0) = 0 := Prod.ext (funext fun _ => by simp [nonce, IdealSigner.Attempt.make, liftVec, modP, b, lift_zero])
    (funext fun _ => by simp [nonce, IdealSigner.Attempt.make, liftVec, modP, b, lift_zero])
  have ok : (tr table msg 0 keying0 keying0 b).Passes := by
    have sh : Short keying0 := ⟨fun _ => by simp [keying0], fun _ => by simp [keying0]⟩
    refine ⟨⟨⟨⟨bits_zero, fun c => ?_⟩, sh⟩, sh⟩, pick0 0, ?_, ?_, ?_⟩
    · show (maskedImage 0 0 0 c).val < _; rw [Witness.image_zero]; simp [q]
    · show pickOf .. = _
      simp only [pickOf, pickAt, Core.pickOn, Hop.eval_bind, Hop.eval_call, n, Prod.fst_zero, Prod.snd_zero, app_zero, add_zero, phase_zero]
      exact pick_table ..
    · have : linearForm (pick0 0).c (cross row 0 0) (gram row 0) = 0 := by simp [linearForm, cross, gram, paired, elt, Poly.mul, sides]
      simp only [Trial.Accepts, tr, b, this, show noise u = 2 ^ 42 by rw [noise, K.th]; decide +kernel, Int.cast_zero, zero_add, add_zero]
      exact accepts_at K
    · simp only [Trial.Bounds, tr, n, show A0 table keying0 = 0 from rfl, Common.image_zero, Prod.fst_zero, Prod.snd_zero, modq_zero, scale_zero, add_zero,
        zero_add, app_zero, phase_zero, show low 0 = 0 from funext fun _ => by simp [low_form, modpm], sub_zero, centred_zero, size_zero]
      refine ⟨short _, Nat.zero_le _, ?_⟩
      rw [show PK.of (keying0.sd.rho, 0) 0 = ⟨key0.1, 0, key0.2⟩ from congrArg (PK.mk key0.1 0 <| high ·) (funext fun _ => by simp [reduceQ]), hints_zero]
      simp [weight]
  rw [PMF.mem_support_iff, trial_at, ← pos_iff_ne_zero]
  have up {α : Type} {p : PMF α} {φ : α → ℝ≥0∞} (a) (h : a ∈ p.support) (h' : 0 < φ a) : 0 < mean p φ :=
    lt_of_lt_of_le (by exact ENNReal.mul_pos h h'.ne') (ENNReal.le_tsum a)
  exact up 0 zero_key (up _ zero_keying (up _ h₁ (up κ (mem_unif _) (up _ hb (by rw [ind_pos (show (tr table msg 0 keying0 keying0 (focus b a)).Passes from ok)]; exact one_pos)))))
attribute [local irreducible] pickOf in
theorem delivers (L : Lined) : Delivers := fun msg e => ⟨passes_pos L msg e, fun l nd h0 => by
  refine (sub_sub_cancel ..).trans_le ((random_le 1 fun g => ?_).trans_eq (by rw [Nat.cast_one, one_mul]; rfl))
  rw [Nat.cast_one, one_mul, trial_at]
  let F (r : Key × Vec 5 ℤ) : Net Key := toss >>= fun κ => sign κ r.1 r.2 msg l e >>= fun y => do
    let _ ← go 3 (.inl (.coordinate (request r.1 msg l))); let _ ← go 3 (.inr (.inl (.last 0 y.1 y.2))); pure r.1
  let out (o : Option Key) : Session τ' × Request τ' := (⟨⟨o.getD default, pair⟩, 0, 3⟩, request (o.getD default) msg l)
  refine le_trans (mean_mono _ fun s hs => ?_) (game_eq (keygen >>= F) out _).ge
  refine le_trans ?_ (Mixes.le_mean (μ := (law₀ s).bind fun x => blocks.map (x, ·))
    (ψ := fun ω => ind (∃ x', (tr g msg s ω.1 x' (focus ω.2.2 e)).Passes)) (Mixes.mono (Mix.bind (P := fun ω o c => (∃ x', (tr g msg s ω.1 x' (focus ω.2.2 e)).Passes) →
      fixed g ((model' caps).delivered (out o) c) True = 1) ((mix_keygen (at_start s)).mono fun x hx o c ⟨eo, B, z, Fr, R, A⟩ => ⟨_, eo, ?_⟩))
      fun _ _ _ => le_of_ind))
  · simp only [blocks, mean_bind, mean_map]
    exact mean_mono _ fun x _ => mean_le _ fun x' _ => mean_mono _ fun κ _ => mean_mono _ fun b _ => ind_mono fun h => ⟨x', h⟩
  by_cases ok : Stores true true g s x
  swap; · exact Must.mix fun _ _ _ _ ⟨_, M⟩ => absurd (stores hs hx M.1.1) ok
  rw [if_pos ok] at A
  obtain ⟨χ, hM⟩ := mem_law₀ hx
  dsimp only [F]
  refine Mix.bind ((mix_toss A R (keyed_holder ok) (by simp)).mono fun κ _ _ c ⟨eκ, z, R, A⟩ => ⟨κ, eκ, ?_⟩)
  letI : Drew := ⟨κ⟩
  refine Mix.must ((mix_sign nd h0 A Fr R keyed_idle (keyed_holder ok) hM fun n t h h' => by simp; omega).mono fun b _ o c h => ?_)
  by_cases P : ∃ x', (tr g msg s x x' (focus b e)).Passes
  swap; · cases o; exacts [fun h => absurd h P, fun _ _ h => absurd h P]
  obtain ⟨x', P⟩ := P
  obtain ⟨⟨K, -⟩, p, hp, acc, bd⟩ := P
  obtain ⟨rfl, ⟨m, w⟩, ⟨z, B⟩, A⟩ := h p hp
  have cv : coverOf true (authOf s χ) 0 (focus b e) p.c = 0 := by
    have : ((focus b e).tries 0).errors row (focus b e).M.1 (loadOf (authOf s χ) 0 (focus b e)).1 p.c ((focus b e).tries 0).mw
        (vOf (authOf s χ) 0 (focus b e) p.c) = 0 := (Try.errors_eq_zero ..).2 ⟨rfl, rfl, by rw [vOf_true]; exact acc⟩
    simp only [coverOf, tryCheck, this, Pi.zero_apply, mul_zero, sum_const_zero, if_true, cover_hides.1]
  have ok := @accepted _ _ g msg s x x' (focus b e) p hs K hp bd
  rw [← reduce_sum (D := 0) (x := x) cv (Stock.key_short hs).1 (by rw [hM]; exact add_zero _) K.2] at ok
  simp only [Option.elim_some]
  refine (yields_go (x := .inl (.coordinate (request (key g s x) msg l))) A (.inl (by simp) fun _ _ _ _ _ e => by cases e)
    (aside_pure (o := none) (l := []) (m' := m.set (run 3 none) (Run.gathering (key g s x) msg)) rfl)).bind fun _ A =>
    (yields_go (x := .inr (.inl _)) A .inr (aside_pure (by
      simp only [Machine.step, set_runs]; exact run_gather (b := focus b e) _ _ _ _ hp (ok (blank g) _ fun _ => rfl)))).bind fun c A => Must.pure fun _ => ?_
  generalize hσ : Sig.mk _ _ _ = σ at A
  have notes (y) : y ∈ c.log.notes 0 3 ↔ y = .signature σ := by rw [mem_notes, A.noted]; simp [note]
  have clean {x : ℕ} (h : ¬ bad x) : c.log.Clean x := ⟨party.2 trivial, fun q => h (A.corrupt ▸ party.1 q)⟩
  have st : c.log.Started 0 0 (.keygen pair (.inl (.keygen 0))) := (A.started ..).2 (by simp [begun])
  have nt : c.log.Noted 0 0 (.key (key g s x)) := (A.noted ..).2 (by simp)
  have live : (model' caps).Live c.log true ⟨⟨key g s x, pair⟩, 0, 3⟩ (request (key g s x) msg l) := by
    refine ⟨A.corrupt ▸ good0.hon, (A.started ..).2 (by simp [begun]), ⟨Subset.rfl, le_rfl, fun j hj cl => ?_, .inl rfl⟩,
      bears (e := id) good0 fun x p => by_contra fun b => p (clean b), ⟨.inr ⟨0, by simp [pair], party.2 ⟨0, _, st, nt⟩⟩, fun y r => ?_⟩, .first⟩
    · obtain rfl : j = 0 := (mem_insert.1 hj).resolve_right fun e => cl.2 (party.2 (A.corrupt ▸ .inl (mem_singleton.1 e)))
      refine ⟨.inr (party.2 ⟨0, _, .inl st, nt⟩), fun p => ?_, party.2 ⟨2, (A.started ..).2 (by simp [begun])⟩, nofun⟩
      obtain ⟨n, p⟩ := party.1 p; simpa [note] using (A.noted ..).1 p
    · obtain rfl : y = ⟨key g s x, pair⟩ := by
        cases r with
        | first => rfl
        | next _ a => obtain ⟨aux, j, -, p⟩ := a; obtain ⟨n, p⟩ := party.1 p; simpa [begun] using (A.started ..).1 p
      exact bears (e := id) good0 fun c p => by_contra fun b => p ⟨party.2 trivial, fun q => b (A.corrupt ▸ (party.1 q).1)⟩
  obtain ⟨nd, ev⟩ := signed_of (g := g) (p := ⟨⟨key g s x, pair⟩, 0, 3⟩) (r := request (key g s x) msg l) notes (by
    subst hσ; exact (Hop.eval_bind g (call (Oracle.expandA _)) _).mpr (ok g (call <| Oracle.hash ·) fun _ => rfl))
  rw [Model.delivered, Option.getD_some, Hop.fixed_eval g (Hop.noDraw_bind nd fun _ => Hop.noDraw_pure _), Hop.eval_bind, Hop.eval_pure,
    PMF.pure_apply, if_pos]
  exact (eq_true ⟨live, ev⟩).symm⟩
omit kit [NeZero kit.m]
theorem lines : Lines := ⟨@delivers lines18 _ lined18, @delivers wide18 _ linedWide⟩
end Block.Requests.Relay
