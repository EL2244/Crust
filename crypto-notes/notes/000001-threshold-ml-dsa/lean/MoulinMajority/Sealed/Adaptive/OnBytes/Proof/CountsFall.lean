import MoulinMajority.Sealed.Adaptive.OnBytes.Proof.CountsBooks
/-! # The calls of a fall, which the books have saved for -/
noncomputable section
namespace MoulinMajority.Adaptive.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Adaptive.Sessions
open MoulinMajority.Sessions (Mac)
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β γ : Type} {D : Form G V} {u : Call G → ℕ} {Kn : Sown G → Prop} {o m e n c : ℕ} {F : List (Party G)} {j : Party G}

theorem Pay.loop {Q : Type} {R : Q → Type} {w : Q → ℕ} (l : List γ) {k} (hk : l.length ≤ k) {f : γ → β → Prog Q R (ForInStep β)}
    (h : ∀ j ∈ l, ∀ s, Pay w (f j s) n fun _ => True) (s) : Pay w (forIn l s f) (k * n) fun _ => True := by
  induction l generalizing k s with
  | nil => exact .ret trivial
  | cons a l ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by simp at hk; omega⟩
    rw [List.forIn_cons]
    refine Pay.up (n := n + k * n) (Pay.bind (h a (.head _) s) fun y _ => ?_) (by rw [Nat.succ_mul]; omega)
    cases y with
    | done => exact .ret trivial
    | yield y => exact ih (by simpa using hk) (fun j v => h j (.tail _ v)) y
theorem corrupt_is (C : Finset (Party G)) : @Setup.corrupt (Bad.of C) G = C := by
  ext j
  simp only [Setup.corrupt, mem_filter, mem_univ, true_and]
  exact ⟨fun ⟨i, hi, e⟩ => Fin.ext e ▸ hi, fun h => ⟨j, h, rfl⟩⟩
theorem among_le (hG : G.Fit) {x : Formed G} (hx : x.1.t.Ok) (l) : #(among x l) ≤ 128 := by
  cases l; exacts [taggers_le hG hx _, parties_le hG hx]
/-- A fall frees what was saved for the party, and for the records that are whole now. -/
theorem saved_fall (new : j ∉ F) {roots roots' : List (Dig × Task G × (Party G → ℕ ⊕ ℕ))} {sources sources' : List (Party G × Source)}
    {fresh fresh' : List (Dig × Party G × Party G)} {formed shut ripe : List (Record G)}
    (s₁ : roots'.Sublist roots) (h₁ : ∀ r ∈ roots', j ∈ r.2.1.parties) (s₂ : sources'.Sublist sources) (h₂ : ∀ x ∈ sources', x.1 = j)
    (s₃ : fresh'.Sublist fresh) (h₃ : ∀ z ∈ fresh', z.2.1 = j ∨ z.2.2 = j) (s₄ : shut.Sublist formed) (h₄ : ∀ z ∈ shut, z.1.2.2 = j)
    (s₅ : ripe.Sublist formed) (h₅ : ∀ z ∈ ripe, ¬ Full formed F z ∧ Full formed (F ++ [j]) z) :
    saved o m e (F ++ [j]) roots sources fresh formed + (roots'.length * (128 * e) + sources'.length * (2 * e) + fresh'.length * e +
      shut.length * retold G o e + ripe.length * ripened G m e) ≤ saved o m e F roots sources fresh formed := by
  have more {i} (v : i ∈ F) : i ∈ F ++ [j] := List.mem_append_left _ v
  have here : j ∈ F ++ [j] := by simp
  have cut (a) (i : Party G) : (if i ∈ F ++ [j] then 0 else a) ≤ if i ∈ F then 0 else a := by
    split_ifs with v w w <;> first | omega | exact (v (more w)).elim
  have a₁ := sum_drop (f := fun r => #(r.2.1.parties \ F.toFinset) * (128 * e)) (g := fun r => #(r.2.1.parties \ (F ++ [j]).toFinset) * (128 * e)) (k := 128 * e) s₁
    (fun r _ => Nat.mul_le_mul_right _ (card_le_card (sdiff_subset_sdiff subset_rfl fun i v => by simp_all))) fun r v => by
      rw [← Nat.succ_mul]
      refine Nat.mul_le_mul_right _ (card_lt_card ⟨sdiff_subset_sdiff subset_rfl fun i v => by simp_all, fun w => ?_⟩)
      simpa using w (show j ∈ _ by simp [h₁ r v, new])
  have a₂ := sum_drop (f := fun x => if x.1 ∈ F then 0 else 2 * e) (g := fun x => if x.1 ∈ F ++ [j] then 0 else 2 * e) (k := 2 * e) s₂
    (fun x _ => cut ..) fun x v => by simp [h₂ x v, new]
  have a₃ := sum_drop (f := fun z => (if z.2.1 ∈ F then 0 else e) + if z.2.2 ∈ F then 0 else e)
    (g := fun z => (if z.2.1 ∈ F ++ [j] then 0 else e) + if z.2.2 ∈ F ++ [j] then 0 else e) (k := e) s₃ (fun z _ => Nat.add_le_add (cut ..) (cut ..)) fun z v => by
      have := cut e z.2.1; have := cut e z.2.2
      rcases h₃ z v with w | w <;> simp only [w, if_pos here, if_neg new] at * <;> omega
  have a₄ := sum_drop (f := fun z => if z.1.2.2 ∈ F then 0 else retold G o e) (g := fun z => if z.1.2.2 ∈ F ++ [j] then 0 else retold G o e) (k := retold G o e) s₄
    (fun z _ => cut ..) fun z v => by simp [h₄ z v, new]
  have a₅ := sum_drop (f := fun z => if Full formed F z then 0 else ripened G m e) (g := fun z => if Full formed (F ++ [j]) z then 0 else ripened G m e)
    (k := ripened G m e) s₅ (fun z _ => by
      split_ifs with v w w <;> try omega
      refine (v fun i x => w i ?_).elim
      rw [corrupt_is] at x ⊢
      exact sdiff_subset_sdiff subset_rfl (fun i v => by simp_all) x) fun z v => by simp [h₅ z v]
  unfold saved; omega

variable (h : Fees u Kn o m e) (hG : G.Fit) {b : Books D}
include h
theorem pay_rerun (l κ d t) (H : Hist G) : Pay u (rerun D j l κ d t H) ((H.length + 1) * (1024 * o)) fun y => Calmed y.2 := by
  have one (v) {s : Memory G} (hs : Calmed s) (x) : Pay u ((Sessions.step (V := V) D.level j l v s 0 x).via (calmly κ)) (1024 * o) fun y => Calmed y.2 := by
    refine ((pay_step (o := o) (s := 0) (t := 0) (c := 0) D.level j l v hs 0 x).via fun y => ?_).up (by simp)
    cases y with
    | ora z => exact .ask (Sum.inl (Act.move (.online (.ora z)), none)) id (h.ora z) fun _ => trivial
    | _ => exact .ret trivial
  induction H with
  | nil => exact (one _ (fun _ _ v => by cases v) _).up (by simp)
  | cons x H ih =>
    rw [rerun]; split
    exacts [.ret fun _ _ v => (by cases v), (Pay.bind ih fun y hy => one _ hy _).up (by rw [List.length_cons, Nat.succ_mul (H.length + 1)])]
include hG
theorem pay_truth (l) {x : Formed G} (hx : x.1.t.Ok) (a) : Pay u (truth b j l x a) (33792 * o + (4 * (G.n * e) + 129 * e)) fun _ => True := by
  cases a with
  | failed => exact Pay.up (n := e + (128 * e + 0)) (Pay.bind (pay_name _ (h.seedsOf ..)) fun _ _ =>
      Pay.bind (.mapM' _ (partners_le hG hx j) fun _ _ => pay_name _ (h.runKey ..)) fun _ _ => .ret trivial) (by omega)
  | view =>
    refine Pay.up (n := e + (G.n * (e + (e + (e + 0))) + (64 * e + (33 * (1024 * o) + G.n * e)))) (Pay.bind (pay_name _ (h.seedsOf ..)) fun seeds _ =>
      Pay.bind (.each fun _ => Pay.bind (pay_name _ (h.runKey ..)) fun _ _ => Pay.bind (pay_name _ (h.ask _)) fun _ _ => Pay.bind (pay_name _ (h.ask _)) fun _ _ => .ret trivial)
      fun κ _ => ?_) (by ring_nf; omega)
    have tail (d : Sessions.Coins G) : Pay u (do
        let y ← rerun D j l κ d x.1.t (x.2.2.take 32); let m := bodyOf y.1.1
        let f := faceOf y.2 0
        pure (x.1.bytes j D m seeds (← if j ∈ f.echo then each G.n fun k => b.echo j k x.1.th (D.wire.said f j (m.entry k)) else pure 0)))
        (33 * (1024 * o) + G.n * e) fun _ => True := by
      refine Pay.bind ((pay_rerun h ..).up (Nat.mul_le_mul_right _ (Nat.succ_le_succ (List.length_take_le ..)))) fun y _ => ?_
      dsimp only; split
      exacts [Pay.bind (m := 0) (.each fun _ => pay_echo h ..) fun _ _ => .ret trivial, .ret trivial]
    dsimp only; split
    exacts [Pay.bind (P := fun _ => True) (.map _ (.each fun _ => .map _ (pay_name _ (h.ask _)))) fun d _ => tail d, (tail 0).up (by omega)]
theorem pay_settling [Bad] (ok : ∀ r ∈ b.roots, r.2.1.Ok) (y) :
    Pay u (settling b j y) ((b.roots.filter (j ∈ ·.2.1.parties)).length * (128 * e)) fun _ => True := by
  refine Pay.bind (m := 0) (Pay.loop _ le_rfl (fun ⟨rid, t, root⟩ v _ => ?_) _) fun _ _ => Pay.up (n := _ * 0 + 0)
    (Pay.bind (Pay.loop _ le_rfl (fun ⟨r, own⟩ _ _ => ?_) _) fun _ _ => .ret trivial) (by simp)
  · dsimp only; split
    swap; · exact .ret trivial
    refine Pay.bind (m := 0) (Pay.loop _ ((honest_le _).trans (parties_le hG (ok _ (List.mem_of_mem_filter v)))) (fun k _ _ => ?_) _) fun _ _ => .ret trivial
    exact Pay.up (n := 0 + (0 + (e + 0))) (Pay.bind (pay_aid _ (h.setStreams ..)) fun _ _ => Pay.bind (pay_aid _ (h.setStreams ..)) fun _ _ =>
      Pay.bind (pay_name _ (h.showKey ..)) fun _ _ => .ret trivial) (by omega)
  · dsimp only; split
    swap; · exact .ret trivial
    refine Pay.bind (n := 0) (m := 0) (P := fun _ => True) ?_ fun _ _ => .ret trivial
    cases Option.filter _ _
    exacts [.ret trivial, .each (n := 0) fun _ => pay_aid _ (h.setDither ..)]
omit hG in
theorem pay_fell (k : Vault G) : Pay u (k.fell cell j) ((k.sources.filter (·.1 = j)).length * (2 * e)) fun k' => k'.fallen = k.fallen ++ [j] ∧ k'.sources = k.sources :=
  Pay.bind (m := 0) (.mapM _ fun _ _ => Pay.up (n := e + (e + 0)) (Pay.bind (pay_cell h _ trivial) fun _ _ => Pay.bind (pay_cell h _ trivial) fun _ _ => .ret trivial)
    (by omega)) fun _ _ => .ret ⟨rfl, rfl⟩
omit h hG in
theorem owe_get {f : Books D → Deed D β} {U} (hf : Owe u ((f b).run b) n U) : Owe u ((get >>= f).run b) n U := hf
omit h hG in
theorem owe_lift {p : Calls G α} {f : α → Deed D β} {U} (hp : Pay u p n fun _ => True) (hf : ∀ a k, c ≤ k → Owe u ((f a).run b) k U) :
    Owe u ((liftM p >>= f : Deed D β).run b) (c + n) U :=
  Owe.bind (p := (liftM p : Deed D α).run b) ((Pay.bind (m := 0) (T := fun r : α × Books D => r.2 = b) hp fun _ _ => .ret rfl).owe (by omega)
    fun ⟨a, _⟩ k e l => by cases e; exact hf a k (by omega))
theorem owe_falling (hb : Fit Kn o m e F c b) (new : j ∉ F) :
    Owe u ((falling j).run b) (c + m) fun r k => Fit Kn o m e F k r.2 ∨ Fit Kn o m e (F ++ [j]) k r.2 := by
  refine owe_get (owe_lift (.ask (Sum.inl (Act.fall j, none)) id (h.act (.fall j) _ nofun) fun _ => trivial) fun y k l => ?_)
  cases y with
  | none => exact .inl (hb.up l)
  | some y =>
    obtain ⟨h₁, h₂, h₃, rfl, h₅⟩ := hb
    let shut := b.formed.filter fun z => ¬ Full b.formed b.vault.fallen z
    let ripe := shut.filter fun z => z.1.2.2 ∉ b.vault.fallen ++ [j] ∧ Full b.formed (b.vault.fallen ++ [j]) z
    have s := saved_fall (o := o) (m := m) (e := e) new (List.filter_sublist (l := b.roots) (p := (j ∈ ·.2.1.parties))) (fun _ v => by simpa using (List.mem_filter.1 v).2)
      (List.filter_sublist (l := b.vault.sources) (p := (·.1 = j))) (fun _ v => by simpa using (List.mem_filter.1 v).2)
      (List.filter_sublist (l := b.fresh) (p := fun z => z.2.1 = j ∨ z.2.2 = j)) (fun _ v => by simpa using (List.mem_filter.1 v).2)
      ((List.filter_sublist (l := shut) (p := (·.1.2.2 = j))).trans List.filter_sublist) (fun _ v => by simpa using (List.mem_filter.1 v).2)
      (show ripe.Sublist _ from List.filter_sublist.trans List.filter_sublist)
      fun _ v => ⟨of_decide_eq_true (List.mem_filter.1 (List.mem_filter.1 v).1).2, (of_decide_eq_true (List.mem_filter.1 v).2).2⟩
    have fit {z} (v : z ∈ ripe) := h₂ z (List.mem_of_mem_filter (List.mem_of_mem_filter v))
    refine Pay.owe (Does.out (u := u) (P := (· = b)) (P' := Fit Kn o m e (b.vault.fallen ++ [j]) (saved o m e (b.vault.fallen ++ [j]) b.roots b.vault.sources b.fresh b.formed))
      (T := fun _ => True) (n := (b.roots.filter (j ∈ ·.2.1.parties)).length * (128 * e) + (0 + ((b.vault.sources.filter (·.1 = j)).length * (2 * e) +
        ((b.fresh.filter fun z => z.2.1 = j ∨ z.2.2 = j).length * e + (0 + ((shut.filter (·.1.2.2 = j)).length * retold G o e +
        (ripe.length * m + (ripe.length * (3 * m + (G.n * e + 257 * e)) + 0)))))))) ?_ b rfl) ?_ fun r a v l => .inr (v.1.up ?_)
    · refine Does.bind (.lift (@pay_settling _ _ _ _ _ _ _ _ _ h hG b (Bad.of _) h₃ y)) fun _ _ => Does.bind (.lift (pay_aid _ (h.fall j))) fun _ _ =>
        Does.bind (.lift (pay_fell h _)) fun ⟨keys, fallen, sources, draws⟩ ⟨v, v'⟩ => ?_
      cases v; cases v'
      refine Does.bind (.lift (.mapM _ fun z _ => ?_)) fun out _ => Does.bind (.set ⟨h₁, h₂, h₃, rfl, le_rfl⟩) fun _ _ =>
        Does.bind (.loop _ le_rfl (fun z v _ => ?_) _) fun _ _ => Does.bind (.loop _ (List.length_filter_le ..) (fun z v _ => ?_) _) fun _ _ =>
        Does.bind (.loop _ le_rfl (fun z v _ => ?_) _) fun _ _ => .ret trivial
      · cases List.find? _ _
        exacts [.ret trivial, .map _ (pay_mark h ..)]
      · have ok := (h₂ z (List.mem_of_mem_filter (List.mem_of_mem_filter v))).1
        exact Does.up (Does.bind (.lift (pay_truth h hG _ ok _)) fun _ _ => Does.bind (n' := 0) (does_opening h _ _ (among_le hG ok _) _) fun _ _ => .ret trivial)
          (by unfold retold; omega)
      · exact Does.bind (n' := 0) (@does_ending _ _ _ _ _ _ _ _ _ _ h _ (Bad.of _) _) fun _ _ => .ret trivial
      · have ok := (fit v).1
        have tail (y) : Spares h (b.vault.fallen ++ [j]) (saved o m e (b.vault.fallen ++ [j]) b.roots b.vault.sources b.fresh b.formed) (do
            opening (D := D) z.1.1 z.1.2.1 (among z.2 z.1.1) z.1.2.2 y; pure (ForInStep.yield PUnit.unit)) (128 * e + (e + 0) + 0) :=
          Does.bind (does_opening h _ _ (among_le hG ok _) _) fun _ _ => .ret trivial
        split
        exacts [(Does.bind (does_plain h (fit v).2) fun y _ => tail y).up (by omega),
          (Does.bind (@does_shownBy _ _ _ _ _ _ _ _ _ _ h _ (Bad.of _) hG _ ok) fun y _ => tail y).up (by omega)]
    all_goals have : ripe.length * ripened G m e = ripe.length * m + ripe.length * (3 * m + (G.n * e + 257 * e)) := (by unfold ripened; ring); omega
end MoulinMajority.Adaptive.Sealed.OnBytes
