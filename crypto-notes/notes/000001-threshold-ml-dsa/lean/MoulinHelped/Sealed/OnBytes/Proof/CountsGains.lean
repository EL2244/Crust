import MoulinHelped.Sealed.OnBytes.Proof.CountsFront
/-! # Gains through the books and the reduction, and the counts of the reduction -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority MoulinHelped.Sessions
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {V α β : Type} {D : Form G V}

theorem own_of {I Q I' Q' : Type} {R : Q → Type} {R' : Q' → Type} {L : Common.Layer I R α I' R' β} {o : Q → Bool} {c : Q' ⊕ L.Z → Bool} {Inv : L.σ → Prop}
    {a k z M n : ℕ} (h₁ : ∀ i, Pay (fun x => (c x).toNat) (L.first i) a fun y => Inv y.2)
    (h₂ : ∀ x s, ¬ o x → Inv s → Pay (fun x => (c x).toNat) (L.host x s) k fun y => Inv y.2)
    (h₃ : ∀ y s, Pay (fun x => (c x).toNat) (L.last y s) z fun _ => True) {A} (hM : Common.Sends o A M) (l : a + (k * M + z) ≤ n) : L.Own o c A n := by
  have (p : Prog Q R α) : ∀ m s n, Law.Calls (!o ·) p m → Inv s → k * m + z ≤ n → L.Mine o c p s n := by
    induction p with
    | ret y => exact fun m s n _ _ l => Law.calls_mono (h₃ y s).calls (by omega)
    | draw d f ih => exact fun m s n v i l b hb => ih b m s n (v b hb) i l
    | ask x f ih =>
      intro m s n v i l
      rw [Layer.Mine]; split_ifs with w
      · exact fun r => ih r _ s n (v.2 r) i ((Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.sub_le ..)) _).trans l)
      have : 1 ≤ m := by simpa [w] using v.1
      obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [Nat.mul_succ] at l
      exact (h₂ x s w i).spends (by omega) fun y j i' l' => ih y.1 m y.2 j (by simpa [w] using v.2 y.1) i' (by omega)
  exact fun i => (h₁ i).spends (by omega) fun y j i' l' => this _ M y.2 j (hM y.1) i' (by omega)
theorem fees_of (c : Call G → Bool) {o m e : ℕ} (h₁ : ∀ z, (c (.inl (.online (.ora z), none))).toNat ≤ o) (h₂ : ∀ x y, ¬ Move.isOra x → (c (.inl (x, y))).toNat ≤ m)
    (h₃ : ∀ y, (c (.inr (.cell y))).toNat ≤ e) (h₄ : ∀ x, ¬ (x matches .cell _ | .ask _) → c (.inr x) = false) :
    Fees (fun x => (c x).toNat) (fun _ => True) o m e :=
  ⟨h₁, fun x v => h₂ x _ fun w => v (by simp [apart, w]), fun x _ _ v _ => h₂ x _ fun w => v (by simp [apart, w]), fun y _ => h₃ y, fun _ _ _ => by simp [h₄], fun _ _ _ => by simp [h₄], fun _ _ _ => by simp [h₄],
    fun _ _ => by simp [h₄], fun _ _ _ => by simp [h₄], fun _ _ _ => by simp [h₄], fun _ _ _ _ => by simp [h₄], fun _ _ _ _ => by simp [h₄],
    fun _ _ => h₂ _ _ nofun⟩
theorem pay_driver {c : Move G → Bool} {n} (h : Law.Calls c D.driver n) : Pay (fun x => (c x).toNat) D.driver n fun _ => True := by
  simpa using Pay.ofCalls (k := 1) h fun _ => by simp
theorem fee_le (G : Setup) (M : ℕ) : fee G 1 0 1 * M ≤ own G M := by
  unfold fee own; exact Nat.mul_le_mul (by omega) (by omega)
variable {pick : Pick D α β}
theorem books_gains (hG : G.Ok) {n₀ A M} {v : Gains} (hD : Law.Calls Move.isOra D.driver n₀) (hv : v.Bounds Threshold.Move.isOracle A)
    (hM : Common.Sends Threshold.Move.isOracle A M) : (v.under id (n₀ + own G M)).Bounds Call.marked ((booksBy D pick).run A) := by
  have h := fees_of (G := G) Call.marked (o := 1) (m := 0) (e := 1) (fun _ => le_rfl) (fun x _ w => by simpa [Call.marked] using w) (fun _ => le_rfl)
    fun x w => by cases x <;> first | rfl | exact (w rfl).elim
  refine (tools.passes _ _ _ _ _ _ _ _ (booksBy D pick) _ Call.marked id fun x b w => ?_).1 ⟨{ log := ⟨([], (some_value D).some), []⟩, kept := [], shown := [] }⟩ A v _
    (own_of (L := booksBy D pick) (a := n₀ + 0) (k := fee G 1 0 1) (z := 0) (Inv := fun b : Books D => b.Fit fun _ => True) (fun _ => pay_alone (pay_first h (pay_driver hD))) (fun x b w hb => pay_alone (pay_front h hG x w hb))
      (fun f b => pay_alone (pay_last h f b)) hM (by have := fee_le G M; omega)) hv
  have one (y : Call G) (u : y.marked) : ∀ k, Weigh Call.marked k (Z := Empty) (V := Nothing) (R' := Call.Ans) (.ask (.inl y) .ret) k := fun k => ⟨u, le_rfl, fun _ => trivial⟩
  rcases x with (z | x) | _ | _ | _
  · exact ⟨_, rfl, one (.inl (.online (.ora z), none)) rfl⟩
  · cases x with
    | cover l y v i =>
      simp only [booksBy, front, Books.ask]
      cases b.pads.lookup (l, y, v, i)
      exacts [⟨_, rfl, one (.inr (.cell (.base (.cover l y v i)))) rfl⟩, ⟨.ret _, rfl, fun _ => trivial⟩]
    | markHash v j i y =>
      simp only [booksBy, front, Books.ask]; split_ifs
      exacts [⟨_, rfl, one (.inr (.cell (.markHash v j i))) rfl⟩, ⟨_, rfl, one (.inr (.cell (.base (.markHash v j i y)))) rfl⟩]
    | _ => exact ⟨_, rfl, one (.inr (.ask _)) rfl⟩
  all_goals cases w

/-! ## The reduction -/
theorem pay_route (c : Move G → Bool) {p : Calls G α} {n P} (h : Pay (fun x => (Sum.elim (fun y => c y.1) (fun _ => false) x).toNat) p n P) (s) :
    Pay (fun x => (onBelow (Z := Cell G) c x).toNat) (p.serve route s) n fun y => P y.1 := h.serve (fun x s => by
  rcases x with x | x
  exacts [.ask (Sum.inl x.1) _ le_rfl fun _ => trivial, (Pay.free _).via fun y => .ask (Sum.inr y) id le_rfl fun _ => trivial]) s
theorem unlayer_own (hG : G.Ok) (c : Move G → Bool) {o m n₀ A M n} (h₁ : ∀ z, (c (.online (.ora z))).toNat ≤ o) (h₂ : ∀ x, ¬ Move.isOra x → (c x).toNat ≤ m)
    (hD : Law.Calls c D.driver n₀) (hM : Common.Sends Threshold.Move.isOracle A M) (l : n₀ + m + (fee G o m 0 * M + m) ≤ n) :
    (unlayerBy D pick).Own Threshold.Move.isOracle (onBelow c) A n := by
  have h := fees_of (G := G) (Sum.elim (fun y => c y.1) fun _ => false) (e := 0) h₁ (fun x _ => h₂ x) (fun _ => le_rfl) fun _ _ => rfl
  exact own_of (L := unlayerBy D pick) (Inv := fun b : Books D × Shelf G => b.1.Fit fun _ => True) (fun _ => .map _ (pay_route c (pay_first h (pay_driver hD)) _))
    (fun x b w hb => .map _ (pay_route c (pay_front h hG x w hb) _)) (fun f b => .map _ (pay_route c (pay_last h f b.1) _)) hM l
theorem weigh_ask (u : Shelf G) (x : Point G) (k) :
    Weigh Move.isOra k (((u.ask x).via fun c => .ask (.inr c) .ret : Prog (Move G ⊕ Cell G) (Two Move.Reply Cell.Ans) _)) (max k 1) := by
  have one (c : Cell G) : Weigh Move.isOra k (((read c).via fun c => .ask (.inr c) .ret : Prog (Move G ⊕ Cell G) (Two Move.Reply Cell.Ans) _)) (max k 1) :=
    ⟨le_max_right .., fun _ => trivial⟩
  cases x with
  | streams rk a b =>
    rw [Shelf.ask]; cases List.find? _ u.keys with
    | none => exact one _
    | some z => dsimp only [Option.elim]; cases u.streams.lookup (z.1, a, b); exacts [one _, trivial]
  | bindKey => rw [Shelf.ask]; cases List.find? _ u.keys <;> exact one _
  | bindSeed y n i c => rw [Shelf.ask]; cases u.seed y i c <;> exact one _
  | dither y rid salt i c =>
    rw [Shelf.ask]; cases u.seed y i c with
    | none => exact one _
    | some z =>
      dsimp only [Option.elim]; split_ifs
      · rw [Shelf.dither]; cases u.dithers.lookup (z, salt, c); exacts [one _, trivial]
      · exact one _
  | _ => exact one _
theorem unlayer_profile : (unlayerBy D pick).Profile Threshold.Move.isOracle Move.isOra (max · 1) := fun x s w => by
  have aided (x : Point G) : (fun r : (_ × Books D) × Shelf G => (r.1.1, r.1.2, r.2)) <$> (((·, s.1) <$> aid (.ask x)).serve route s.2) =
      (·, s) <$> (s.2.ask x).via fun c => .ask (.inr c) .ret := by
    show _ <$> ((((·, s.2) <$> s.2.ask x).via _) >>= _) = _
    generalize s.2.ask x = p
    induction p with
    | ret => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask y k ih => exact congrArg (Prog.ask _) (funext ih)
  have one (c : Cell G) (k) : Weigh (Q' := Move G) (R' := Move.Reply) Move.isOra k (V := Cell.Ans) (.ask (.inr c) .ret) (max k 1) := ⟨le_max_right .., fun _ => trivial⟩
  rcases x with (z | x) | _ | _ | _
  · exact ⟨.ask (.inl (.online (.ora z))) .ret, rfl, fun k => And.intro rfl ⟨le_max_left .., fun _ => trivial⟩⟩
  · cases x with
    | cover l y v i =>
      simp only [unlayerBy, unlayer, front, Books.ask]
      cases s.1.pads.lookup (l, y, v, i)
      exacts [⟨_, rfl, one (.base (.cover l y v i))⟩, ⟨.ret _, rfl, fun _ => trivial⟩]
    | markHash v j i y =>
      simp only [unlayerBy, unlayer, front, Books.ask]; split_ifs
      exacts [⟨_, rfl, one (.markHash v j i)⟩, ⟨_, rfl, one (.base (.markHash v j i y))⟩]
    | _ => exact ⟨_, aided _, weigh_ask _ _⟩
  all_goals cases w
theorem unlayer_passes (hG : G.Ok) {n₀ M₀ S₀ M A} (room : Room D.driver n₀ M₀ S₀ M) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (∀ v : Gains, v.Bounds Threshold.Move.isOracle A → (v.under (max · 1) (n₀ + own G M)).Bounds Move.isOra ((unlayerBy D pick).run A)) ∧
      Common.Sends Move.isOra ((unlayerBy D pick).run A) (moves M₀ M) := by
  have p := tools.passes _ _ _ _ _ _ _ _ (unlayerBy D pick) _ _ _ unlayer_profile
  refine ⟨fun v => p.1 ⟨⟨{ log := ⟨([], (some_value D).some), []⟩, kept := [], shown := [] }, {}⟩⟩ A v _
    (unlayer_own (o := 1) (m := 0) hG _ (fun _ => le_rfl) (fun x w => by simpa using w) room.2.1 hM ?_),
    p.2.1 A _ (unlayer_own (o := 0) (m := 1) hG _ (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) room.2.2.1 hM ?_)⟩
  · have := fee_le G M; have : fee G 1 0 0 * M ≤ fee G 1 0 1 * M := Nat.mul_le_mul_right _ (by unfold fee; omega); omega
  · simp only [fee, moves]; omega

/-! ## Gains that grow -/
theorem mono_counted (q : ℕ) : Mono (.counted q) := by
  refine ⟨fun n n' μ μ' l a b => ?_, fun n n' m μ l a => ?_, fun n n' μ l a => ?_⟩ <;> simp only [Gains.counted] <;>
    have l' : (n : ℝ) ≤ n' := Nat.cast_le.2 l
  · exact ⟨le_rfl, by gcongr, le_rfl, by positivity⟩
  · exact ⟨le_rfl, by gcongr, le_rfl, by positivity⟩
  · refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_ zero_le_two) a
    have (k : ℕ) : (k : ℝ) * (k - 1) ≤ ((k + 1 : ℕ) : ℝ) * ((k + 1 : ℕ) - 1) := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]
    have := monotone_nat_of_le_succ (f := fun k : ℕ => (k : ℝ) * (k - 1)) this (Nat.add_le_add_left l q)
    simpa using this
theorem mono_quantum (q d h : ℕ) : Mono (.quantum q d h) := by
  refine ⟨fun n n' μ μ' l a b => ?_, fun n n' m μ l a => ?_, fun n n' μ l a => ?_⟩ <;> simp only [Gains.quantum] <;>
    have l' : (n : ℝ) ≤ n' := Nat.cast_le.2 l
  · exact ⟨by gcongr, by gcongr, by positivity, by positivity⟩
  · exact ⟨by gcongr, by gcongr, by positivity, by positivity⟩
  · gcongr
theorem Mono.under {v : Gains} (h : Mono v) (c : ℕ) : Mono (v.under id c) :=
  ⟨fun _ _ _ _ l => h.hide _ _ _ _ (Nat.add_le_add_right l _), fun _ _ _ _ l => h.fresh _ _ _ _ (Nat.add_le_add_right l _),
    fun _ _ _ l => h.collide _ _ _ (Nat.add_le_add_right l _)⟩
theorem enough_signers {t : Task G} (ne : t matches .batch ..) (h : t.Ok) : G.threshold t.committee ≤ #t.signers := by
  cases t with
  | batch S key K =>
    obtain ⟨-, e, sub⟩ := h.2.2.1
    refine (show G.threshold key.committee = #K.signers from e.symm).trans_le ((card_le_card fun x m => ?_).trans (card_image_le (f := G.point)))
    obtain ⟨j, u, rfl⟩ := mem_image.1 (sub m)
    exact mem_image_of_mem _ (mem_filter.2 ⟨u, m⟩)
  | _ => cases ne
theorem few_budget {V : Type} {D : Form G V} (w : Log (layered D)) (bad : ∀ j, w.Corrupt j → j ∈ G.corrupt)
    (ok : ∀ i run x y t rid n notes, .step i run x (y, some (t, rid, n)) notes ∈ w.events → t.Ok ∧ t matches .batch ..) (h : FewForks D w) :
    Budget w := fun i run x y t rid n notes m => by
  have few := h i run x y t rid n notes m
  have ok := ok i run x y t rid n notes m
  by_contra u
  have : t.signers ⊆ (t.signers ∩ G.corrupt) ∪ {j ∈ t.signers \ G.corrupt | ¬ (ages w j rid).Nodup} := fun j v => by
    by_cases c : j ∈ G.corrupt
    exacts [mem_union_left _ (mem_inter.2 ⟨v, c⟩), mem_union_right _ (mem_filter.2 ⟨mem_sdiff.2 ⟨v, c⟩, fun g => u ⟨j, v, fun b => c (bad j b), g⟩⟩)]
  have := (card_le_card this).trans (card_union_le ..)
  have := enough_signers (by have := ok.2; revert this; cases t <;> simp) ok.1
  omega
theorem exact_signers (ok : G.Ok) {t : Task G} (ne : t matches .batch ..) (h : t.Ok) : #t.signers ≤ G.threshold t.committee := by
  cases t with
  | batch S key K =>
    obtain ⟨-, e, -⟩ := h.2.2.1
    refine (card_le_card_of_injOn G.point (t := K.signers) (fun j m => (mem_filter.1 (mem_coe.1 m)).2) ?_).trans_eq e
    exact (ok.2 key.committee).1.injOn.mono fun j m => h.1 (mem_filter.1 (mem_coe.1 m)).1
  | _ => cases ne
theorem budget_few {V : Type} {D : Form G V} (ok : G.Ok) (w : Log (layered D)) (bad : ∀ j ∈ G.corrupt, w.Corrupt j)
    (fit : ∀ i run x y t rid n notes, .step i run x (y, some (t, rid, n)) notes ∈ w.events → t.Ok ∧ t matches .batch ..)
    (b : Budget w) : FewForks D w := fun i run x y t rid n notes m => by
  obtain ⟨g, mg, hg, nd⟩ := b i run x y t rid n notes m
  have f := fit i run x y t rid n notes m
  have le := exact_signers ok f.2 f.1
  have dj : Disjoint (t.signers ∩ G.corrupt) {j ∈ t.signers \ G.corrupt | ¬ (ages w j rid).Nodup} :=
    disjoint_left.2 fun j u v => (mem_sdiff.1 (mem_filter.1 v).1).2 (mem_inter.1 u).2
  rw [← card_union_of_disjoint dj]
  refine lt_of_lt_of_le (card_lt_card ⟨fun j u => ?_, fun s => ?_⟩) le
  · exact (mem_union.1 u).elim (fun u => (mem_inter.1 u).1) fun u => (mem_sdiff.1 (mem_filter.1 u).1).1
  · exact (mem_union.1 (s mg)).elim (fun u => hg (bad g (mem_inter.1 u).2)) fun u => (mem_filter.1 u).2 nd
theorem fewHits : FewHits := fun _ _ _ w ok bad fit => ⟨few_budget w (fun j => (bad j).1) fit, budget_few ok w (fun j => (bad j).2) fit⟩
theorem byCommittee : ByCommittee := fun G V D w e hG he few i run x y t rid n notes m => by
  obtain ⟨ok, a⟩ := few i run x y t rid n notes m
  have b := he t.committee (ok.2.1.mono ok.1)
  have c := (card_le_card (inter_subset_inter_right (u := G.corrupt) (fun j v => ok.1 (signers_in t v) : t.signers ⊆ _))).trans (hG.2 t.committee).2.1
  omega
end MoulinHelped.Sealed.OnBytes
