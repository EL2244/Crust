import MoulinMajority.Sealed.Adaptive.Moves.Proof.CountsBooks
/-! # The calls of a fall, which the books have saved for -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes.Moves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions hiding Room Given
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β γ : Type} {W : Gear G} {u : Deed G → ℕ} {Kn : Sown G → Prop} {o m e n c : ℕ} {F : List (Party G)} {j : Party G}

theorem among_le (hG : G.Fit) {x : Formed G} (hx : x.seat.proc.t.Ok) (l) : #(among x l) ≤ 256 := by
  cases l; exacts [tagging_le hG hx _, (parties_le hG hx).trans (by omega)]
theorem sum_cut {l : List γ} {p q : γ → Prop} [DecidablePred p] [DecidablePred q] (k) (r : γ → Bool) (mono : ∀ z, p z → q z) (h : ∀ z, r z → ¬ p z ∧ q z) :
    (l.map fun z => if q z then 0 else k).sum + (l.filter r).length * k ≤ (l.map fun z => if p z then 0 else k).sum :=
  sum_drop List.filter_sublist (fun z _ => by split_ifs with v w w <;> first | omega | exact (v (mono z w)).elim) fun z v => by simp [h z (List.mem_filter.1 v).2]
theorem mate_opens {s : Chest G} {p} (v : (s.mate j p).isSome) : ¬ Opened s.vault.fallen p ∧ Opened (s.vault.fallen ++ [j]) p := by
  unfold Chest.mate at v; split_ifs at v with a b c
  exacts [(nomatch v), ⟨a, .inl (by simp [b])⟩, ⟨a, .inr (by simp [c])⟩, (nomatch v)]
/-- The names that get values, the names in key runs, the calls for wide integers and the draws that the fall of j shows. -/
def shows (e : ℕ) (s : Chest G) (j : Party G) : ℕ := (s.named.filter fun z => z.hidden ∧ (s.mate j (pairOf z.i z.j)).isSome).length * (2 * e) + (s.flowing j).length * (9 * e) +
  (s.asked.filter (·.1 = j)).length * (3 * e) + (s.vault.sources.filter (·.1 = j)).length * (2 * e)
theorem kept_fall (s : Chest G) (new : j ∉ s.vault.fallen) : kept e (s.vault.fallen ++ [j]) s + shows e s j ≤ kept e s.vault.fallen s := by
  have more {p} (v : Opened s.vault.fallen p) : Opened (s.vault.fallen ++ [j]) p := v.imp (List.mem_append_left _) (List.mem_append_left _)
  have a₁ := sum_cut (l := s.vault.sources) (p := (·.1 ∈ s.vault.fallen)) (q := (·.1 ∈ s.vault.fallen ++ [j])) (2 * e) (·.1 = j) (fun _ => List.mem_append_left _)
    fun z v => by simp [of_decide_eq_true v, new]
  have a₂ := sum_cut (l := s.named) (p := fun z => Opened s.vault.fallen (pairOf z.i z.j)) (q := fun z => Opened (s.vault.fallen ++ [j]) (pairOf z.i z.j)) (2 * e)
    (fun z => z.hidden ∧ (s.mate j (pairOf z.i z.j)).isSome) (fun _ => more) fun z v => mate_opens (of_decide_eq_true v).2
  have a₃ := sum_cut (l := s.truth) (p := fun z => Opened s.vault.fallen z.1.2) (q := fun z => Opened (s.vault.fallen ++ [j]) z.1.2) (9 * e)
    (fun z => (s.mate j z.1.2).isSome) (fun _ => more) fun z => mate_opens
  have a₄ := sum_cut (l := s.offs) (p := fun z => Opened s.vault.fallen z.2.1) (q := fun z => Opened (s.vault.fallen ++ [j]) z.2.1) (9 * e)
    (fun z => (s.mate j z.2.1).isSome) (fun _ => more) fun z => mate_opens
  have a₅ := sum_cut (l := s.asked) (p := (·.1 ∈ s.vault.fallen)) (q := (·.1 ∈ s.vault.fallen ++ [j])) (3 * e) (·.1 = j) (fun _ => List.mem_append_left _)
    fun z v => by simp [of_decide_eq_true v, new]
  have l : (s.flowing j).length = (s.truth.filter fun z => (s.mate j z.1.2).isSome).length + (s.offs.filter fun z => (s.mate j z.2.1).isSome).length := by
    simp only [Chest.flowing, List.length_append, List.length_filterMap_eq_countP, Option.isSome_map, List.countP_eq_length_filter]
  unfold kept shows; rw [l, Nat.add_mul]; omega
/-- A fall frees what was saved for the party, and for the records whose keys are out now. -/
theorem saved_fall (new : j ∉ F) {roots roots' : List (Dig × Task G × (Party G → ℕ ⊕ ℕ))} {fresh fresh' : List (Dig × Party G × Party G)} {formed shut ripe : List (Entry G)}
    (s₁ : roots'.Sublist roots) (h₁ : ∀ r ∈ roots', j ∈ r.2.1.parties) (s₃ : fresh'.Sublist fresh) (h₃ : ∀ z ∈ fresh', z.2.1 = j ∨ z.2.2 = j)
    (s₄ : shut.Sublist formed) (h₄ : ∀ z ∈ shut, z.1.2.2 = j) (s₅ : ripe.Sublist formed) (h₅ : ∀ z ∈ ripe, ¬ Full W formed F z ∧ Full W formed (F ++ [j]) z) :
    saved W o m e (F ++ [j]) roots fresh formed + (roots'.length * (128 * e) + fresh'.length * (3 * e) + shut.length * retold G o e + ripe.length * ripened G m e) ≤
      saved W o m e F roots fresh formed := by
  have here : j ∈ F ++ [j] := by simp
  have cut (a) (i : Party G) : (if i ∈ F ++ [j] then 0 else a) ≤ if i ∈ F then 0 else a := by
    split_ifs with v w w <;> first | omega | exact (v (List.mem_append_left _ w)).elim
  have a₁ := sum_drop (f := fun r => #(r.2.1.parties \ F.toFinset) * (128 * e)) (g := fun r => #(r.2.1.parties \ (F ++ [j]).toFinset) * (128 * e)) (k := 128 * e) s₁
    (fun r _ => Nat.mul_le_mul_right _ (card_le_card (sdiff_subset_sdiff subset_rfl fun i v => by simp_all))) fun r v => by
      rw [← Nat.succ_mul]
      refine Nat.mul_le_mul_right _ (card_lt_card ⟨sdiff_subset_sdiff subset_rfl fun i v => by simp_all, fun w => ?_⟩)
      simpa using w (show j ∈ _ by simp [h₁ r v, new])
  have a₃ := sum_drop (f := fun z => (if z.2.1 ∈ F then 0 else 3 * e) + if z.2.2 ∈ F then 0 else 3 * e)
    (g := fun z => (if z.2.1 ∈ F ++ [j] then 0 else 3 * e) + if z.2.2 ∈ F ++ [j] then 0 else 3 * e) (k := 3 * e) s₃ (fun z _ => Nat.add_le_add (cut ..) (cut ..)) fun z v => by
      have := cut (3 * e) z.2.1; have := cut (3 * e) z.2.2
      rcases h₃ z v with w | w <;> simp only [w, if_pos here, if_neg new] at * <;> omega
  have a₄ := sum_drop (f := fun z => if z.1.2.2 ∈ F then 0 else retold G o e) (g := fun z => if z.1.2.2 ∈ F ++ [j] then 0 else retold G o e) (k := retold G o e) s₄
    (fun z _ => cut ..) fun z v => by simp [h₄ z v, new]
  have a₅ := sum_drop (f := fun z => if Full W formed F z then 0 else ripened G m e) (g := fun z => if Full W formed (F ++ [j]) z then 0 else ripened G m e)
    (k := ripened G m e) s₅ (fun z _ => by
      split_ifs with v w w <;> first | omega | exact (v (w.mono (fun _ _ => id) (List.subset_append_left ..))).elim) fun z v => by simp [h₅ z v]
  unfold saved; omega

variable (h : Fees u Kn o m e) (hG : G.Fit) {b : Books W}
include h
theorem pay_calmly (κ) (x : Need G) : Pay u (calmly κ x) (Need.w o 0 0 0 x) fun _ => True := by
  cases x with
  | ora z => exact .ask (Sum.inl (Step.ora z)) id (h.ora z) fun _ => trivial
  | _ => exact .ret trivial
theorem pay_rerun (l κ d t) (H : Path G) : Pay u (rerun W j l κ d t H) ((H.length + 1) * (1024 * o)) fun y => Calmed y.2 := by
  have one (v) {s : Memory G} (hs : Calmed s) (x) : Pay u ((Sessions.step (V := Unit) (formOf W).level j l v s 0 x).via (calmly κ)) (1024 * o) fun y => Calmed y.2 :=
    ((pay_step (formOf W).level j l v hs 0 x).via (pay_calmly h κ)).up (by simp)
  induction H with
  | nil => exact (one _ (fun _ _ v => by cases v) _).up (by simp)
  | cons x H ih =>
    rw [rerun]; split
    exacts [.ret fun _ _ v => (by cases v), (Pay.bind ih fun y hy => one _ hy _).up (by rw [List.length_cons, Nat.succ_mul (H.length + 1)])]
theorem pay_rerunKey (a v κ) {wide} (hw : ∀ x, Pay u (wide x) e fun _ => True) (H : Path G) :
    Pay u (rerunKey j a v κ wide H) (H.length * (e + 1024 * o)) fun y => Calmed y.2.1 := by
  induction H with
  | nil => exact .map _ (((pay_less (pay_dealt (o := o) (f := fun _ => 0) (t := 0) (c := 0)) fun x => by cases x <;> exact le_rfl).via (pay_calmly h κ)).mono (by simp) fun _ w => w.1)
  | cons x H ih =>
    rw [rerunKey, List.length_cons, Nat.succ_mul]
    refine Pay.bind ih fun y hy => pay_ite (fun _ => .ret fun _ _ w => by cases w) fun _ => ?_
    have tail (w) : Pay u ((replied j a.t y.2.1 v a.rid w x.1 x.2.1 0).via (calmly κ)) (1024 * o) fun y => Calmed y.2.1 :=
      ((pay_replied hy ..).via (pay_calmly h κ)).up (by simp)
    exact pay_ite (fun _ => Pay.bind (P := fun _ => True) (.map _ (hw _)) fun w _ => tail w) fun _ => (tail 0).up (by omega)
theorem pay_behind (y : Held G) (s v) : Pay u (y.behind j s v) e fun _ => True := by
  rw [Held.behind]; cases y.wide s v <;> exact pay_extra h _
theorem pay_shown (y : Held G) (rid k) : Pay u (b.shown j y rid k) (2 * e) fun _ => True := by
  unfold Books.shown; split
  exacts [.ret trivial, Pay.up (n := e + (e + 0)) ((pay_extra h _).bind fun _ _ => (pay_extra h _).bind fun _ _ => .ret trivial) (by omega)]
theorem pay_fell (s : Chest G) (y : Held G) : Pay u (s.fell shelved extra true j (b.shown j y) (y.behind j)) (shows e s j - (s.flowing j).length * (2 * e))
    fun s' => s'.vault.fallen = s.vault.fallen ++ [j] ∧ ∀ F, kept e F s' = kept e F s := by
  refine Pay.up (n := _ * (2 * e) + (_ * (e + (2 * e + (e + (e + 2 * e)))) + (_ * (e + (e + (e + 0))) + (_ * (e + (e + 0)) + 0 + 0)))) (Pay.bind (.mapM _ fun _ _ => .map _ (pay_value h _)) fun _ _ =>
    Pay.bind (.mapM _ fun ⟨rid, k, x, sure⟩ _ => (pay_extra h _).bind fun _ _ => (pay_shown h ..).bind fun _ _ => ?_) fun _ _ =>
    Pay.bind (.mapM _ fun _ _ => (pay_named _ (h.answers (.seedsOf ..) trivial)).bind fun _ _ => (pay_extra h _).bind fun _ _ => (pay_behind h ..).bind fun _ _ => .ret trivial) fun _ _ =>
    Pay.bind (P := fun k => k.fallen = s.vault.fallen ++ [j] ∧ k.sources = s.vault.sources) (Pay.bind (.mapM _ fun _ _ => (pay_cell h (.drawn ..) trivial).bind fun _ _ =>
      (pay_cell h (.secret ..) trivial).bind fun _ _ => .ret trivial) fun _ _ => .ret ⟨rfl, rfl⟩) fun k v => .ret ⟨v.1, fun F => by simp only [kept, v.2]⟩) ?_
  · have two {γ δ : Type} (a b : γ) {f : γ → Deeds G δ} (v : ∀ x, Pay u (f x) e fun _ => True) : Pay u ([a, b].mapM f) (2 * e) fun _ => True :=
      (Pay.mapM [a, b] fun x _ => v x).mono le_rfl fun _ _ => trivial
    refine pay_ite (fun _ => Pay.up (n := 0 + 2 * e) (Pay.bind (P := fun _ => True) (.ret trivial) fun _ _ => ?_) (by omega)) fun _ => (pay_extra h _).bind fun _ _ =>
      (pay_extra h _).bind fun _ _ => Pay.up (n := 0 + 2 * e) (Pay.bind (P := fun _ => True) (.ret trivial) fun _ _ => ?_) (by omega)
    all_goals exact two _ _ fun _ => .map _ (pay_extra h _)
  · unfold shows; ring_nf; omega
include hG
theorem pay_truth (y) {x : Formed G} (hx : x.seat.proc.t.Ok) (a) : Pay u (truth b j y x a) (33792 * o + (17 * (G.n * e) + 385 * e)) fun _ => True := by
  have tail (seeds) : Pay u (if a matches .failed then do
        pure (disclosure ((places x.seat.proc.t j).map seeds) (← (partners x.seat.proc.t j).mapM fun k => b.under j k (x.seat.ring k) x.seat.ring.new (.run x.seat.proc.rid (pairOf j k)))) else do
      let a := x.seat.proc; let batch : Bool := a.t matches .batch ..
      let κ ← each G.n fun k => let h := x.seat.ring k
        if ¬ batch ∧ b.chest.Noted j k h a.rid then (b.ref a.rid j k + ·) <$> if b.chest.truth.lookup (a.rid, pairOf j k) = some h then pure 0 else do
          pure (← extra (.off h a.rid j k), ← extra (.off h a.rid k j))
        else if batch then do
          let y ← b.under j k (x.seat.ring k) x.seat.ring.new (.run a.rid (pairOf j k)); pure (← b.ask (.streams y (nums none ∅ j k)), ← b.ask (.streams y (nums none ∅ k j)))
        else do pure (← b.flow j k h x.seat.ring.new a.rid (j, k), ← b.flow j k h x.seat.ring.new a.rid (k, j))
      let v := (keyIn a.t).elim 0 fun k => if j ∈ a.t.parties then y.share k else 0
      let y ← if batch then do
          let salt := (a.past.getLastD {}).sid
          let d : Sessions.Coins G ← if j ∈ a.t.rounders then (fun v _ => v) <$> each 64 fun c => ditherAt j <$> aid (.ask (.dither (seeds c) a.rid salt (G.point j) c)) else pure 0
          rerun W j ((keyIn a.t).toList.map (j, ·, v)) κ d a.t (x.path.take 32)
        else (fun y => (y.1, y.2.1)) <$> rerunKey j a v κ (y.behind j a.source) (x.path.take 32)
      let m := bodyOf y.1.1; let f := faceOf y.2 0
      pure (a.bytes j (formOf W) m seeds (← if j ∈ f.echo then each G.n fun k => b.echo j x.seat.ring k true a.th (W.said f j (m.entry k)) else pure 0)))
      (33792 * o + (17 * (G.n * e) + 384 * e)) fun _ => True := by
    refine pay_ite (fun _ => Pay.up (n := 128 * (3 * e) + 0) (Pay.bind (.mapM' _ (partners_le hG hx j) fun _ _ => pay_under h _ _ (.run ..)) fun _ _ => .ret trivial) (by omega)) fun _ => ?_
    refine Pay.up (n := G.n * (7 * e + (7 * e + 0)) + (64 * e + 33 * (1024 * o) + G.n * (3 * e))) (Pay.bind (.each fun k => pay_ite (fun _ => .map _ (pay_ite (fun _ => .ret trivial)
      fun _ => Pay.up (n := e + (e + 0)) ((pay_extra h _).bind fun _ _ => (pay_extra h _).bind fun _ _ => .ret trivial) (by omega))) fun _ =>
      pay_ite (fun _ => Pay.up (n := 3 * e + (e + (e + 0))) ((pay_under h _ _ (.run ..)).bind fun _ _ => (pay_ask h (.streams ..)).bind fun _ _ =>
      (pay_ask h (.streams ..)).bind fun _ _ => .ret trivial) (by omega)) fun _ => (pay_flow h ..).bind fun _ _ => (pay_flow h ..).bind fun _ _ => .ret trivial) fun κ _ => ?_) (by ring_nf; omega)
    have last (y : Out G × Memory G) : Pay u (do
        let m := bodyOf y.1.1; let f := faceOf y.2 0
        pure (x.seat.proc.bytes j (formOf W) m seeds (← if j ∈ f.echo then each G.n fun k => b.echo j x.seat.ring k true x.seat.proc.th (W.said f j (m.entry k)) else pure 0)))
        (G.n * (3 * e)) fun _ => True :=
      pay_ite (fun _ => Pay.bind (m := 0) (.each fun _ => pay_echo h ..) fun _ _ => .ret trivial) fun _ => .ret trivial
    have l := List.length_take_le 32 x.path
    refine pay_ite (fun _ => ?_) fun _ => Pay.bind (P := fun _ => True) (.map _ ((pay_rerunKey h _ _ _ (pay_behind h _ _) _).mono
      ((Nat.mul_le_mul_right _ l).trans (by omega)) fun _ _ => trivial)) fun y _ => last y
    have run (v d) : Pay u (rerun W j v κ d x.seat.proc.t (x.path.take 32)) (33 * (1024 * o)) fun _ => True :=
      (pay_rerun h ..).mono (Nat.mul_le_mul_right _ (Nat.succ_le_succ l)) fun _ _ => trivial
    exact pay_ite (fun _ => Pay.up (n := 64 * e + (33 * (1024 * o) + G.n * (3 * e))) (Pay.bind (P := fun _ => True) (.map _ (.each fun _ => .map _ (pay_named _ (h.answers (.ask _) trivial))))
      fun d _ => (run _ d).bind fun y _ => last y) (by omega)) fun _ => ((run _ 0).bind fun y _ => last y).up (by omega)
  exact pay_ite (fun _ => Pay.up (n := e + _) ((pay_named _ (h.answers (.seedsOf ..) trivial)).bind fun s _ => tail s) (by omega)) fun _ => (tail 0).up (by omega)
theorem pay_settling [Bad] (ok : ∀ r ∈ b.roots, r.2.1.Ok) (y) :
    Pay u (settling b j y) ((b.roots.filter fun r => j ∈ r.2.1.parties ∧ r.2.1 matches .batch ..).length * (128 * e)) fun _ => True := by
  refine Pay.bind (m := 0) (Pay.loop _ le_rfl (fun ⟨rid, t, root⟩ v _ => ?_) _) fun _ _ => .ret trivial
  dsimp only; split
  swap; · exact .ret trivial
  refine Pay.bind (m := 0) (Pay.loop _ ((honest_le _).trans (parties_le hG (ok _ (List.mem_of_mem_filter v)))) (fun k _ _ => ?_) _) fun _ _ => ?_
  · exact Pay.up (n := 0 + (0 + (e + 0))) (Pay.bind (pay_aid _ (h.setStreams ..)) fun _ _ => Pay.bind (pay_aid _ (h.setStreams ..)) fun _ _ =>
      Pay.bind (pay_named _ (h.showKey ..)) fun _ _ => .ret trivial) (by omega)
  split
  swap; · exact .ret trivial
  refine Pay.bind (n := 0) (m := 0) (P := fun _ => True) ?_ fun _ _ => .ret trivial
  cases Option.filter _ _
  exacts [.ret trivial, .each (n := 0) fun _ => pay_aid _ (h.setDither ..)]
omit h hG in
theorem owe_get {f : Books W → Work W β} {U} (hf : Owe u ((f b).run b) n U) : Owe u ((get >>= f).run b) n U := hf
omit h hG in
theorem owe_lift {p : Deeds G α} {f : α → Work W β} {U} (hp : Pay u p n fun _ => True) (hf : ∀ a k, c ≤ k → Owe u ((f a).run b) k U) :
    Owe u ((liftM p >>= f : Work W β).run b) (c + n) U :=
  Owe.bind (p := (liftM p : Work W α).run b) ((Pay.bind (m := 0) (T := fun r : α × Books W => r.2 = b) hp fun _ _ => .ret rfl).owe (by omega)
    fun ⟨a, _⟩ k e l => by cases e; exact hf a k (by omega))
theorem owe_falling (hb : Solvent Kn o m e F c b) (new : j ∉ F) :
    Owe u ((falling j).run b) (c + m) fun r k => Solvent Kn o m e F k r.2 ∨ Solvent Kn o m e (F ++ [j]) k r.2 := by
  refine owe_get (owe_lift (pay_deed h (.fall j) nofun) fun y k l => ?_)
  cases y with
  | none => exact .inl (hb.up l)
  | some y =>
    obtain ⟨h₁, h₂, h₃, rfl, h₅⟩ := hb
    let F := b.chest.vault.fallen
    let shut := b.formed.filter fun z => ¬ Full W b.formed F z
    let ripe := shut.filter fun z => z.1.2.2 ∉ F ++ [j] ∧ Full W b.formed (F ++ [j]) z
    have s := saved_fall (W := W) (o := o) (m := m) (e := e) new (List.filter_sublist (l := b.roots) (p := fun r => j ∈ r.2.1.parties ∧ r.2.1 matches .batch ..))
      (fun _ v => (of_decide_eq_true (List.mem_filter.1 v).2).1)
      (List.filter_sublist (l := b.fresh) (p := fun z => z.2.1 = j ∨ z.2.2 = j)) (fun _ v => by simpa using (List.mem_filter.1 v).2)
      ((List.filter_sublist (l := shut) (p := (·.1.2.2 = j))).trans List.filter_sublist) (fun _ v => by simpa using (List.mem_filter.1 v).2)
      (show ripe.Sublist _ from List.filter_sublist.trans List.filter_sublist)
      fun _ v => ⟨of_decide_eq_true (List.mem_filter.1 (List.mem_filter.1 v).1).2, (of_decide_eq_true (List.mem_filter.1 v).2).2⟩
    have s' := kept_fall (e := e) b.chest new
    have fit {z} (v : z ∈ ripe) := h₂ z (List.mem_of_mem_filter (List.mem_of_mem_filter v))
    refine Pay.owe (Does.out (u := u) (P := (· = b)) (P' := Solvent Kn o m e (F ++ [j]) (kept e (F ++ [j]) b.chest + saved W o m e (F ++ [j]) b.roots b.fresh b.formed))
      (T := fun _ => True) (n := (b.roots.filter fun r => j ∈ r.2.1.parties ∧ r.2.1 matches .batch ..).length * (128 * e) + (0 + ((b.chest.flowing j).length * (2 * e) +
        (shows e b.chest j - (b.chest.flowing j).length * (2 * e) + ((b.fresh.filter fun z => z.2.1 = j ∨ z.2.2 = j).length * (3 * e) + (0 + ((shut.filter (·.1.2.2 = j)).length * retold G o e +
        (ripe.length * m + (ripe.length * (2 * m + (3 * (G.n * e) + 1153 * e)) + 0))))))))) ?_ b rfl) ?_ fun r a v l => .inr (v.1.up ?_)
    · refine Does.bind (.lift (@pay_settling _ _ _ _ _ _ _ _ h hG b (Bad.of _) h₃ y)) fun _ _ => Does.bind (.lift (pay_aid _ (h.fall j))) fun _ _ =>
        Does.bind (.lift (.mapM _ fun _ _ => .map _ (pay_shown h ..))) fun refs _ => Does.bind (.lift (pay_fell h _ y)) fun s ⟨v, v'⟩ => ?_
      dsimp only
      rw [v]
      refine Does.bind (.lift (.mapM _ fun z _ => ?_)) fun out _ => Does.bind (.set ⟨h₁, h₂, h₃, v, (congrArg (· + _) (v' _)).le⟩) fun _ _ =>
        Does.bind (.loop _ le_rfl (fun z v _ => ?_) _) fun _ _ => Does.bind (.loop _ (List.length_filter_le ..) (fun z v _ => ?_) _) fun _ _ =>
        Does.bind (.loop _ le_rfl (fun z v _ => ?_) _) fun _ _ => .ret trivial
      · cases List.find? _ _
        exacts [.ret trivial, .map _ (pay_mark h ..)]
      · have ok := (h₂ z (List.mem_of_mem_filter (List.mem_of_mem_filter v))).1
        exact Does.up (Does.bind (.lift (pay_truth h hG _ ok _)) fun _ _ => Does.bind (n' := 0) (does_opening h _ _ (among_le hG ok _) _) fun _ _ => .ret trivial)
          (by unfold retold; omega)
      · exact Does.bind (n' := 0) (does_ending (ι := Bad.of _) h _) fun _ _ => .ret trivial
      · have ok := (fit v).1
        have tail (y) : Spares h (F ++ [j]) (kept e (F ++ [j]) b.chest + saved W o m e (F ++ [j]) b.roots b.fresh b.formed) (do
            opening (W := W) z.1.1 z.1.2.1 (among z.2 z.1.1) z.1.2.2 z.2.seat.ring y; pure (ForInStep.yield PUnit.unit)) (769 * e + 0) :=
          Does.bind (does_opening h _ _ (among_le hG ok _) _) fun _ _ => .ret trivial
        split
        exacts [(Does.bind (does_plain (ι := Bad.of _) h (fit v).2) fun y _ => tail y).up (by omega),
          (Does.bind (does_shownBy (ι := Bad.of _) h hG ok) fun y _ => tail y).up (by omega)]
    all_goals
      have : ripe.length * ripened G m e = ripe.length * m + ripe.length * (2 * m + (3 * (G.n * e) + 1153 * e)) := by unfold ripened; ring
      have : (b.chest.flowing j).length * (2 * e) ≤ shows e b.chest j := by unfold shows; ring_nf; omega
      simp only [F, shut, ripe] at *; omega
end MoulinMajority.Adaptive.Sealed.OnBytes.Moves
