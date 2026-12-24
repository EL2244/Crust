import KeyMoves.Proof.BlameFinds

/-! # The replay names a role that is not good -/
noncomputable section
namespace KeyMoves
open Finset Function Common Classical
variable {T : Sorts} {X : Type} {D : Design T} {C : Picks T} {A : Cheats T X} {S : Prop} {z : Move T} {y : Talk T} {b : Board T} {e₁ e₂ e₃ : ℝ} {q q' : ℕ}
  {t : Pos T → Val T} {s s' : State T} {p n : ℕ} {r : Run T} {j : Role}

theorem Goes.readings {ι α : Type} {ok} {l : List ι} {c : ι → Code T α} {d} {w w' : Stage T X} {o} (e : Goes ok (l.mapM fun i => (i, ·) <$> KeyMoves.reading (c i) d) w o w') :
    w' = w ∧ ∀ g : ι → α, (∀ i a, Leads ok (c i).run a → a = some (g i)) → o = l.map fun i => (i, g i) := by
  induction l generalizing o with
  | nil => exact ⟨e.pure.2, fun _ _ => e.pure.1⟩
  | cons i l ih =>
    rw [List.mapM_cons] at e
    obtain ⟨a, w₁, e₁, e⟩ := e.bind; obtain ⟨o', w₂, e₂, e⟩ := e.bind; obtain ⟨rfl, rfl⟩ := e.pure
    obtain ⟨a', e₃, rfl⟩ := e₁.map
    obtain rfl := e₃.reading
    refine ⟨(ih e₂).1, fun g h => ?_⟩
    obtain ⟨x, u, v⟩ := (leads_map ..).1 e₃
    rw [(ih e₂).2 g h, ← (Prod.mk.inj v).1, h i x u]; rfl
/-- The salts that the new roles have shown. -/
def Move.salts (early : Role → Option (ℕ → Key T)) : List (Key T) :=
  (roles ∅ y.S').flatMap fun j => (early j).toList.flatMap fun e => (rising (z.K'.all.erase j.index)).map e
theorem mem_salts {early k} : k ∈ Move.salts (z := z) (y := y) early ↔ ∃ j ∈ roles ∅ y.S', ∃ e ∈ early j, ∃ u ∈ z.K'.all.erase j.index, e u = k := by
  simp only [Move.salts, List.mem_flatMap, Option.mem_toList, List.mem_map, mem_rising, Option.mem_def]
def cellsUnder (ks : List (Key T)) : Led T X (Key T → Cell T → Prop) := fun w => pure (fun k c => k ∈ ks ∧ (k, c) ∈ w.2.1.bound, w)
theorem knows_key {i l : Role} (a : s.Knows D (y.leaf i l).half) (c : s.Knows D (y.leaf l i).half) : s.Knows D ((z.form D y i).key D l) := by
  simp only [State.Knows] at a c
  simp only [Run.key, Talk.replay]
  split <;> simp only [State.Knows, knows, a, c, or_true, and_self, decide_true]

section
variable (D A z y b) (shares : ℕ → T.B) (lists : Option (T.B × (Role → List T.B)))
/-- The replay after the disclosure, where `B` holds the cells under honest hashes. -/
def Move.readAll (m : X) (B : Key T → Cell T → Prop) [∀ k c, Decidable (B k c)] : Led T X (Outcome T) := do
  let clear ← (y.olds.flatMap fun i => y.cast.map (i, ·)).mapM fun x => (x, ·) <$> reading (dealt D (z.ring D) (b.seed x.1.index) z.K.f z.K'.f x.2) ([], 0)
  let pads ← (y.olds.flatMap fun i => (y.cast.filter (· ≠ i)).map (i, ·)).mapM fun x => (x, ·) <$> reading ((z.form D y x.1).pads D x.2 x.1 x.2 (z.size x.2)) ([], 0)
  y.stop (z.finds D y b shares lists (z.early D A y b m) B (fun i l => (clear.lookup (old i, l)).getD ([], 0)) fun i l => (pads.lookup (old i, l)).getD ([], 0))
def Move.afterShut (shut : Found) (st : State T) (m : X) (next : Led T X (Outcome T)) : Led T X (Outcome T) :=
  if shut ≠ [] then y.stop shut else
  let shut := judge y.cast (z.early D A y b m) fun j e => if j.new then ∀ u ∈ z.K'.all.erase j.index, st.Knows D (e u) else st.Knows D (e 0) ∧ e 0 = b.seed j.index
  if shut ≠ [] then y.stop shut else next
end
theorem replay_eq {shares lists} : z.replay D C A y b shares lists = disclosure D C A z.invite z.good y >>= fun shut => now >>= fun st => memory >>= fun m =>
    z.afterShut D A y b shut st m (cellsUnder (Move.salts (z := z) (y := y) (z.early D A y b m)) >>= fun B => z.readAll D A y b shares lists m B) := by
  have e : z.replay D C A y b shares lists = disclosure D C A z.invite z.good y >>= fun shut => now >>= fun st => memory >>= fun m =>
    z.afterShut D A y b shut st m (z.readAll D A y b shares lists m fun k c => (k, c) ∈ st.bound) := rfl
  have e' (w : Stage T X) : z.readAll D A y b shares lists w.1 (fun k c => (k, c) ∈ w.2.1.bound) =
      (fun B => z.readAll D A y b shares lists w.1 B) fun k c => k ∈ Move.salts (z := z) (y := y) (z.early D A y b w.1) ∧ (k, c) ∈ w.2.1.bound := by
    exact bind_congr fun clear => bind_congr fun pads => congrArg y.stop
      (finds_congr fun j hj e he u hu x => (and_iff_right (mem_salts.2 ⟨j, hj, e, he, u, hu, rfl⟩)).symm)
  have at_ {shut st m} {c c' : Led T X (Outcome T)} {w} (h : c w = c' w) : z.afterShut D A y b shut st m c w = z.afterShut D A y b shut st m c' w := by
    unfold Move.afterShut
    split
    · rfl
    dsimp only
    split
    exacts [rfl, h]
  exact e.trans (bind_congr fun shut => funext fun w => at_ (shut := shut) (st := w.2.1) (m := w.1) (w := w) (congrFun (e' w) w))
theorem ends_replay (hD : D.Ok e₁ e₂ e₃) (hA : ∀ x l, Law.Calls Act.opensCoin (A.acts x l) q) (sub : ∀ l ∈ y.cast, l ∈ z.invite.invited) {shares lists} :
    z.Ends D C A S q (z.replay D C A y b shares lists) (z.AtReplay D C A S y b shares lists) := by
  let Shown (out : Found) (t : Pos T → Val T) (w : Stage T X) : Prop := z.Bound D C A S y b t w ∧ Just S A z.good y.cast out ∧
    (∀ l ∈ y.cast, z.good l = true → l ∉ out.map (·.1) →
      ∀ key ∈ (z.form D y l).early D (z.invite.owner l) (y.num l) (z.invite.side l.new) l.index, w.2.1.Knows D key) ∧ ∃ w₀, z.AtReplay D C A S y b shares lists t w₀
  let Halves (w : Stage T X) : Prop := ∀ i ∈ y.cast, ∀ l ∈ y.cast, l ∈ z.invite.peers i → w.2.1.Knows D (y.leaf i l).half
  rw [replay_eq]
  refine Move.Ends.le (q := q + 0) (Enacts.bind (Mid := fun out w => out = [] → Halves w) ((Acted.disclosure hA).shows (Post := fun t out w => Shown out t w)
    fun t w out w' _ a e _ => ?_) (fun w out w' _ e c => by subst c; exact e.disclosure_knows) fun shut => ?_) le_rfl
  · obtain ⟨a₁, a₂, a₃, a₄⟩ := e.disclosure hD.names a.reached a.apart a.nodup a.runs a.steady
    exact ⟨⟨a.toBase.still a₁ a₂, a.dealt, a.sealed.before a₂.toBefore⟩, a₃, a₄, w, a⟩
  refine .now (fun _ _ => rfl) fun σ => .memory fun m => ?_
  unfold Move.afterShut
  refine .ite (fun ne => .pure fun t w _ a => a.1.toBase.stop a.2.1 (by simp [ne])) fun e₀ => ?_
  obtain rfl := not_not.1 e₀
  have kn {w : Stage T X} (h : w.2.1.seen = σ) {k} : σ.Knows D k ↔ w.2.1.Knows D k := h ▸ Iff.rfl
  refine .ite (fun ne => .pure fun t w pre a => a.1.toBase.stop (.judge fun j hj g => .inr ⟨_, if_pos g, ?_⟩) (by simp only [ne_eq, List.append_eq_nil_iff, ne, and_false, not_false_eq_true])) fun e₁ => ?_
  · have := a.2.2.1 j hj g List.not_mem_nil
    obtain ⟨_ | _, j⟩ := j
    · have e := a.1.dealt.own j (mem_S.2 hj) (good_old.1 g)
      exact decide_eq_true ⟨(kn pre.1.2).2 (this _ (List.mem_singleton.2 e)), rfl⟩
    · exact decide_eq_true fun u hu => (kn pre.1.2).2 (this _ (List.mem_map.2 ⟨u, mem_rising.2 hu, rfl⟩))
  have pass {j} (hj : j ∈ y.cast) := (passes_judge hj).1 fun c => List.not_mem_nil ((not_not.1 e₁) ▸ c :)
  let Pre (w : Stage T X) : Prop := w.2.1.seen = σ ∧ Halves w
  refine Enacts.mono (Pre := Pre) (q := 0 + (0 + (0 + 0))) ?_ le_rfl (fun w c => ⟨c.1.2, c.1.1 rfl⟩) (fun _ _ _ h => h) fun _ _ _ h => h
  refine .bind (Mid := fun _ => Pre) ((Acted.cells (f := id) fun w c k hk => ?_).shows (Post := fun t B w => Shown [] t w ∧
    B = fun k c => k ∈ Move.salts (z := z) (y := y) (z.early D A y b m) ∧ (k, c) ∈ w.2.1.bound) fun t w B w' _ a e _ => by cases e; exact ⟨a, rfl⟩)
    (fun w B w' c e => by cases e; exact c) fun B => ?_
  · obtain ⟨j, hj, e, he, u, hu, rfl⟩ := mem_salts.1 hk
    obtain ⟨e', he', ok⟩ := pass (mem_news.1 hj).2
    cases he'.symm.trans he
    rw [if_pos (mem_news.1 hj).1] at ok
    exact (kn c.1).1 (of_decide_eq_true ok u hu)
  refine .bind (Mid := fun _ => Pre) ((Acted.dealt fun w c x hx => ?_).shows (Post := fun t clear w => (Shown [] t w ∧ _) ∧
    clear = List.map (fun x : Role × Role => (x, z.clear D t b.seed x.1.index x.2)) _) fun t w o w' _ a e _ => by
      obtain ⟨rfl, u⟩ := e.readings
      exact ⟨a, u _ fun x a e => ((plain_dealt ..).leads_on.1 e).symm.trans (val_dealt ..)⟩) (fun w o w' c e => e.readings.1 ▸ c) fun clear => ?_
  · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨e', -, ok⟩ := pass (mem_olds.1 hi).2
    rw [if_neg (by simp [(mem_olds.1 hi).1])] at ok
    replace ok := of_decide_eq_true ok
    exact (kn c.1).1 (ok.2 ▸ ok.1)
  refine .bind (Mid := fun _ => Pre) ((Acted.pads fun w c x hx => ?_).shows (Post := fun t pads w => ((Shown [] t w ∧ _) ∧ _) ∧
    pads = List.map (fun x : Role × Role => (x, (z.form D y x.1).padsV D t x.2 x.1 x.2 (z.size x.2))) _) fun t w o w' _ a e _ => by
      obtain ⟨rfl, u⟩ := e.readings
      exact ⟨a, u _ fun x a e => ((plain_pads ..).leads_on.1 e).symm.trans (val_pads ..)⟩) (fun w o w' c e => e.readings.1 ▸ c) fun pads => ?_
  · obtain ⟨i, hi, hx⟩ := List.mem_flatMap.1 hx
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hl, ne⟩ := List.mem_filter.1 hl
    obtain ⟨o, hi⟩ := mem_olds.1 hi
    have peer : l ∈ z.invite.peers i := mem_peers.2 ⟨sub l hl, of_decide_eq_true ne, by simp [o]⟩
    exact knows_key (c.2 i hi l hl peer) (c.2 l hl i hi (peers_symm peer (sub i hi)))
  refine .pure fun t w _ ⟨⟨⟨⟨a, _, _, w₀, a₀⟩, eB⟩, ec⟩, ep⟩ => ?_
  have old_ {i} (hi : i ∈ y.S) : old i ∈ y.olds := mem_olds.2 ⟨rfl, mem_S.1 hi⟩
  obtain ⟨u, v⟩ := finds_fair (A := A) (early := z.early D A y b m) (B := B) (c := fun i l => (clear.lookup (old i, l)).getD ([], 0))
    (pd := fun i l => (pads.lookup (old i, l)).getD ([], 0)) a.dealt
    (fun i hi l hl => by rw [ec, lookup_pairs (List.mem_flatMap.2 ⟨_, old_ hi, List.mem_map.2 ⟨l, hl, rfl⟩⟩)]; rfl)
    (fun i hi l hl ne => by rw [ep, lookup_pairs (List.mem_flatMap.2 ⟨_, old_ hi, List.mem_map.2 ⟨l, List.mem_filter.2 ⟨hl, decide_eq_true ne⟩, rfl⟩⟩)]; rfl)
    (fun j hj g => ⟨_, if_pos (good_new.2 g), fun u hu => ⟨(a.sealed.own j hj g u hu).1, eB ▸
      ⟨mem_salts.2 ⟨_, mem_news.2 ⟨rfl, mem_S'.1 hj⟩, _, if_pos (good_new.2 g), u, hu, rfl⟩, (a.sealed.own j hj g u hu).2⟩⟩⟩) a₀.own a₀.said a₀.fault
  exact a.toBase.halt u.just fun s _ c => v s (List.append_eq_nil_iff.1 c).2

end KeyMoves
