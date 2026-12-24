import MoulinMajority.Sealed.OnBytes.ChosenMoves.Proof.CountsFront
/-! # Gains through the books and the reduction, and the counts of the reduction -/
noncomputable section
namespace MoulinMajority.Sealed.OnBytes.ChosenMoves
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority.Sessions hiding Use Oracle Form Link Cell Books Both move counts play Place Book cell answer front relay toGame startRuns failing forgery model setup opening moves Room
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β ω : Type} {W : Wire G} {pick : Pick G ω}

theorem dues_of (c : Call G → Bool) {o m e : ℕ} (h₁ : ∀ z, (c (.inl (.online (.ora z), none))).toNat ≤ o) (h₂ : ∀ x y, ¬ Move.isOra x → (c (.inl (x, y))).toNat ≤ m)
    (h₃ : ∀ y, (c (.inr (.inl (.cell y)))).toNat ≤ e) (h₅ : ∀ y, (c (.inr (.inr y))).toNat ≤ e) (h₄ : ∀ x, ¬ (x matches .cell _ | .ask _) → c (.inr (.inl x)) = false)
    (h₆ : ∀ y, (c (.inr (.inl (.ask y)))).toNat ≤ e) :
    Dues (fun x => (c x).toNat) (fun _ => True) o m e :=
  ⟨fun x => h₂ x _, fun _ _ _ _ _ => h₂ _ _ nofun, h₁, fun x n => by cases x <;> first | exact le_rfl | exact n.elim, fun y _ => h₃ y, h₅,
    fun _ _ _ => by simp [h₄], fun _ _ _ => by simp [h₄], fun _ _ _ => by simp [h₄], fun _ _ => by simp [h₄], fun _ _ _ => by simp [h₄], fun _ _ _ => by simp [h₄],
    fun _ _ _ _ => by simp [h₄], fun _ _ _ _ => by simp [h₄], h₆⟩
theorem fee_le (G : Setup) (M : ℕ) : fee G 1 0 1 * M ≤ own G M := by
  unfold fee own; exact Nat.mul_le_mul (by omega) (by omega)
def blank (W : Wire G) : Books W × Dict G := ({ log := ⟨([], ()), []⟩, shown := [] }, {})
theorem books_gains (hG : G.Ok) {A M} {v : Gains} (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (v.under id (own G M)).Bounds Call.marked ((booksBy W pick).run A) := by
  have h := dues_of (G := G) Call.marked (o := 1) (m := 0) (e := 1) (fun _ => le_rfl) (fun x _ w => by simpa [Call.marked] using w) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun x w => by cases x <;> first | rfl | exact (w rfl).elim) fun _ => le_rfl
  refine (tools.passes _ _ _ _ _ _ _ _ (booksBy W pick) _ Call.marked id fun x b w => ?_).1 ⟨blank W⟩ A v _
    (own_of (L := booksBy W pick) (a := 0) (k := fee G 1 0 1) (z := 0) (Inv := fun b : Books W × Dict G => b.1.Fit fun _ => True) (fun _ => pay_alone (pay_first h))
      (fun x b w hb => pay_alone (pay_front h hG x w hb)) (fun f b => pay_alone (pay_last h f b.2)) hM (by have := fee_le G M; omega)) hv
  have one (y : Call G) (u : y.marked) : ∀ k, Weigh Call.marked k (Z := Empty) (V := Nothing) (R' := Call.Ans) (.ask (.inl y) .ret) k := fun k => ⟨u, le_rfl, fun _ => trivial⟩
  rcases x with ((z | x) | x) | _ | _ | _
  · exact ⟨_, rfl, one (.inl (.online (.ora z), none)) rfl⟩
  · cases x with
    | cover l y v i =>
      simp only [booksBy, front, inFront, Books.ask]
      cases (b.1.who v i).bind fun i => b.1.pads.lookup (l, y, v, i)
      exacts [⟨_, rfl, one (.inr (.inl (.cell (.base (.cover l y v i))))) rfl⟩, ⟨.ret _, rfl, fun _ => trivial⟩]
    | markHash v j i y =>
      simp only [booksBy, front, inFront, Books.ask]; split <;> (try split_ifs)
      exacts [⟨_, rfl, one (.inr (.inl (.cell (.markHash v _ _)))) rfl⟩, ⟨_, rfl, one (.inr (.inl (.cell (.base (.markHash v j i y))))) rfl⟩,
        ⟨_, rfl, one (.inr (.inl (.cell (.base (.markHash v j i y))))) rfl⟩]
    | _ => exact ⟨_, rfl, one (.inr (.inl (.ask _))) rfl⟩
  · cases x with
    | half k i j y =>
      simp only [booksBy, front, inFront, Books.more]; split_ifs
      exacts [⟨_, rfl, one (.inr (.inr (.half i j y))) rfl⟩, ⟨_, rfl, one (.inr (.inr (.base (.half k i j y)))) rfl⟩]
    | _ => exact ⟨_, rfl, one (.inr (.inr (.base _))) rfl⟩
  all_goals cases w

/-! ## The reduction -/
theorem pay_route (c : Move G → Bool) {p : Calls G α} {n P} (h : Pay (fun x => (Sum.elim (fun y => c y.1) (fun _ => false) x).toNat) p n P) (s) :
    Pay (fun x => (onBelow (Z := Cell G ⊕ Extra G) c x).toNat) (p.serve route s) n fun y => P y.1 := h.serve (fun x s => by
  rcases x with x | x | x
  exacts [.ask (Sum.inl x.1) _ le_rfl fun _ => trivial, (Pay.free _).via fun y => .ask (Sum.inr (Sum.inl y)) id le_rfl fun _ => trivial,
    .ask (Sum.inr (Sum.inr x)) _ le_rfl fun _ => trivial]) s
theorem unlayer_own (hG : G.Ok) (c : Move G → Bool) {o m A M n} (h₁ : ∀ z, (c (.online (.ora z))).toNat ≤ o) (h₂ : ∀ x, ¬ Move.isOra x → (c x).toNat ≤ m)
    (hM : Common.Sends Threshold.Move.isOracle A M) (l : 0 + (fee G o (3 * m) 0 * M + m) ≤ n) : (unlayerBy W pick).Own Threshold.Move.isOracle (onBelow c) A n := by
  have h := dues_of (G := G) (Sum.elim (fun y => c y.1) fun _ => false) (e := 0) h₁ (fun x _ => h₂ x) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => rfl) fun _ => le_rfl
  exact own_of (L := unlayerBy W pick) (Inv := fun b : (Books W × Dict G) × Shelf G => b.1.1.Fit fun _ => True) (fun _ => .map _ (pay_route c (pay_first h) _))
    (fun x b w hb => .map _ (pay_route c (pay_front h hG x w hb) _)) (fun f b => .map _ (pay_route c (pay_last h f b.1.2) _)) hM l
abbrev Under (G : Setup) := Prog (Move G ⊕ Cell G ⊕ Extra G) (Two Move.Reply (Two Cell.Ans Extra.Ans))
theorem weigh_wider {p : Cells G α} {k n} (h : Weigh Move.isOra k ((p.via fun c => .ask (.inr c) .ret : Prog (Move G ⊕ Cell G) (Two Move.Reply Cell.Ans) _)) n) :
    Weigh Move.isOra k ((p.via fun c => .ask (.inr (.inl c)) .ret : Under G _)) n := by
  induction p generalizing n with
  | ret => trivial
  | draw => exact h
  | ask x g ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem weigh_ask (u : Shelf G) (x : Spot G) (k) :
    Weigh Move.isOra k (((u.ask x).via fun c => .ask (.inr c) .ret : Prog (Move G ⊕ Cell G) (Two Move.Reply Cell.Ans) _)) (max k 1) := by
  have one (c : Cell G) : Weigh Move.isOra k (((read c).via fun c => .ask (.inr c) .ret : Prog (Move G ⊕ Cell G) (Two Move.Reply Cell.Ans) _)) (max k 1) :=
    ⟨le_max_right .., fun _ => trivial⟩
  cases x with
  | streams rk n =>
    rw [Shelf.ask]; cases List.find? _ u.keys with
    | none => exact one _
    | some z => dsimp only [Option.elim]; cases u.streams.lookup _; exacts [one _, trivial]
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
theorem unlayer_profile : (unlayerBy W pick).Profile Threshold.Move.isOracle Move.isOra (max · 1) := fun x s w => by
  have aided (x : Spot G) : (fun r : (_ × Books W × Dict G) × Shelf G => (r.1.1, r.1.2, r.2)) <$> (((fun r : (_ × Books W) × Dict G => (r.1.1, r.1.2, r.2)) <$>
      ((·, s.1.1) <$> aid (.ask x)).serve (translate false) s.1.2).serve route s.2) = (·, s) <$> (s.2.ask x).via fun c => .ask (.inr (.inl c)) .ret := by
    show _ <$> ((((·, s.2) <$> s.2.ask x).via _) >>= _) = _
    generalize s.2.ask x = p
    induction p with
    | ret => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask y k ih => exact congrArg (Prog.ask _) (funext ih)
  have one (c : Cell G ⊕ Extra G) (k) : Weigh (Q' := Move G) (R' := Move.Reply) Move.isOra k (V := Two Cell.Ans Extra.Ans) (.ask (.inr c) .ret) (max k 1) :=
    ⟨le_max_right .., fun _ => trivial⟩
  rcases x with ((z | x) | x) | _ | _ | _
  · exact ⟨.ask (.inl (.online (.ora z))) .ret, rfl, fun k => And.intro rfl ⟨le_max_left .., fun _ => trivial⟩⟩
  · cases x with
    | cover l y v i =>
      simp only [unlayerBy, unlayer, front, inFront, Books.ask]
      cases (s.1.1.who v i).bind fun i => s.1.1.pads.lookup (l, y, v, i)
      exacts [⟨_, rfl, one (.inl (.base (.cover l y v i)))⟩, ⟨.ret _, rfl, fun _ => trivial⟩]
    | markHash v j i y =>
      simp only [unlayerBy, unlayer, front, inFront, Books.ask]; split <;> (try split_ifs)
      exacts [⟨_, rfl, one (.inl (.markHash v _ _))⟩, ⟨_, rfl, one (.inl (.base (.markHash v j i y)))⟩, ⟨_, rfl, one (.inl (.base (.markHash v j i y)))⟩]
    | _ => exact ⟨_, aided _, fun k => weigh_wider (weigh_ask _ _ k)⟩
  · cases x with
    | half k i j y =>
      simp only [unlayerBy, unlayer, front, inFront, Books.more]; split_ifs
      exacts [⟨_, rfl, one (.inr (.half i j y))⟩, ⟨_, rfl, one (.inr (.base (.half k i j y)))⟩]
    | source a => exact ⟨_, rfl, one (.inr (.base (.source a)))⟩
    | pad k r a => exact ⟨_, rfl, one (.inr (.base (.pad k r a)))⟩
    | context a b c => exact ⟨_, rfl, one (.inr (.base (.context a b c)))⟩
    | coins a t i j => exact ⟨_, rfl, one (.inr (.base (.coins a t i j)))⟩
    | wide a => exact ⟨_, rfl, one (.inr (.base (.wide a)))⟩
    | cohort a b => exact ⟨_, rfl, one (.inr (.base (.cohort a b)))⟩
  all_goals cases w
theorem unlayer_passes (hG : G.Ok) {M A} (hM : Common.Sends Threshold.Move.isOracle A M) :
    (∀ v : Gains, v.Bounds Threshold.Move.isOracle A → (v.under (max · 1) (own G M)).Bounds Move.isOra ((unlayerBy W pick).run A)) ∧
      Common.Sends Move.isOra ((unlayerBy W pick).run A) (moves M) := by
  have p := tools.passes _ _ _ _ _ _ _ _ (unlayerBy W pick) _ _ _ unlayer_profile
  refine ⟨fun v => p.1 ⟨⟨blank W, {}⟩⟩ A v _ (unlayer_own (o := 1) (m := 0) hG _ (fun _ => le_rfl) (fun x w => by simpa using w) hM ?_),
    p.2.1 A _ (unlayer_own (o := 0) (m := 1) hG _ (fun _ => le_rfl) (fun _ _ => Bool.toNat_le _) hM ?_)⟩
  · have := fee_le G M; have : fee G 1 (3 * 0) 0 * M ≤ fee G 1 0 1 * M := Nat.mul_le_mul_right _ (by unfold fee; omega); omega
  · simp only [fee, moves]; omega
theorem counted_by {n M A} (hG : G.Ok) (hA : ∀ i, Law.Calls Threshold.Move.isOracle (A i) n) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (∀ i, Law.Calls Move.isOra ((unlayerBy W pick).run A i) (n + own G M)) ∧ Common.Sends Move.isOra ((unlayerBy W pick).run A) (moves M) := by
  refine ⟨fun _ => ?_, (unlayer_passes hG hM).2⟩
  have run : (unlayerBy W pick).run A () = aside (laws Cell.law Extra.law) (Prod.fst <$> ((booksBy W pick).run A ()).serve route {}) := by
    have e : Hop.play ((fun r => (r.1.1, r.1.2, r.2)) <$> (first W).serve route {}) (Law.nest (fun x s => front x s) route) (fun f s => Prod.fst <$> (lastBy pick f s.1.2).serve route s.2) A =
        Prod.fst <$> (Hop.play (first W) (fun x s => front x s) (fun f s => lastBy pick f s.2) A).serve route {} := by
      rw [Hop.play, Hop.play, Sessions.serve_bind', _root_.map_bind, bind_map_left]
      refine congrArg _ (funext fun y => ?_)
      rw [Sessions.serve_bind', _root_.map_bind, Sessions.serve_nest, bind_map_left]
    rw [books_play, ← e]; rfl
  have c := books_calls (W := W) (pick := pick) (o := 1) (m := 0) (e := 0) (j := 1) (q := n) hG (Sum.elim (fun y => y.1.isOra) fun _ => false)
    (dues_of _ (fun _ => le_rfl) (fun x _ w => by simpa using w) (fun _ => le_rfl) (fun _ => le_rfl) (fun _ _ => rfl) fun _ => le_rfl) (fun _ => le_rfl) (fun _ => Nat.zero_le _)
    (fun _ _ => Nat.zero_le _) (fun _ => Nat.zero_le _) hM (.inr hA)
  have := fee_le G M; have : fee G 1 (3 * 0) 0 * M ≤ fee G 1 0 1 * M := Nat.mul_le_mul_right _ (by unfold fee; omega)
  rw [run]
  refine Law.calls_mono (n := 0 + (fee G 1 (3 * 0) 0 * M + 1 * n + 0)) ?_ (by omega)
  refine Pay.calls (P := fun _ => True) (Pay.map _ (Pay.serve (P := fun _ => True) (Pay.map _ (pay_route (P := fun _ => True) Move.isOra
    ((Pay.ofCalls (k := 1) c fun _ => (Nat.mul_one _).ge).up (Nat.mul_one _).le) _)) (fun x s => ?_) _))
  rcases x with x | x
  · exact .ask x _ le_rfl fun _ => trivial
  · simp only [Common.keeps]; cases s x; exacts [fun _ _ => trivial, trivial]
theorem counted_holds : Counted := fun G _ _ _ _ hG hA hM => counted_by (pick := passedOn G) hG hA hM
end MoulinMajority.Sealed.OnBytes.ChosenMoves
