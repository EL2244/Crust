import MoulinHelped.Sealed.OnBytes.ChosenMoves.Proof.CountsGains
import MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem.Proof.Data
/-! # Counts and gains through the books, for each law -/
noncomputable section
namespace MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
open Classical Finset Function Common Common.Threshold Common.Hop
open MoulinMajority
open MoulinHelped.Sessions hiding Room Given
open Moulin.Proof.Box (Ora X)
open Shared.Games Moulin.Proof
variable {G : Setup} {α β : Type} {W : Wire G} {Kn : Sown G → Prop} {o m e tk : ℕ} {w : Call G → ℕ} {same : Bool} [Data] {pick : Pick G α}

theorem pay_first (h : Dues w Kn o m e tk) : Pay w (first W same) 0 fun r => r.2.1.Fit Kn :=
  .map _ ((show Pay (deedFee w m tk) (atFirst W) 0 fun r => r.2.Fit Kn from Pay.map _ (pay_atFirst (Kn := Kn))).serve (pay_translate h.move) _)
theorem books_play (A) : (booksBy W pick).run A () = Hop.play (first W) (fun x s => front x s) (fun f s => lastBy pick f s.2) A := by
  rw [← alone_aside (booksBy W pick).ν (Hop.play ..), alone, via_play]; rfl

/-! ## The books are blind -/
theorem books_few (hG : G.Ok) (f : Call G → Option β) (g : Sown G → β) (h : ∀ K, Dues (outside f K) (g · ∈ K) 0 0 0 0)
    (h₁ : ∀ x, f (.inr (.inl (.ask x))) = none) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : Few f ((booksBy W pick).run A ()) ∅ M := by
  rw [books_play]
  refine Lists.play (Inv := fun b K => b.1.Fit (g · ∈ K)) (pay_first (h ∅)) (fun x b K S hb l => ?_) (fun y b K => pay_last (h K) y b.2) hM
  have same {y : Threshold.Move.Reply x × Books W × Dict G} (w : y.2.1.Fit (g · ∈ K)) {S} (l : S ⊆ K) :
      ∃ K', y.2.1.Fit (g · ∈ K') ∧ S ⊆ K' ∧ #K' ≤ #K + (!Threshold.Move.isOracle x).toNat := ⟨K, w, l, Nat.le_add_right ..⟩
  have once {p : Deeds G (Threshold.Move.Reply x × Books W)} (v : Pay (deedFee (outside f K) 0 0) p 0 fun r => r.2.Fit (g · ∈ K)) :
      Lists f ((fun r => (r.1.1, r.1.2, r.2)) <$> p.serve (translate false) b.2) S fun y S =>
        ∃ K', y.2.1.Fit (g · ∈ K') ∧ S ⊆ K' ∧ #K' ≤ #K + (!Threshold.Move.isOracle x).toNat :=
    ((Pay.map (T := fun y => y.2.1.Fit (g · ∈ K)) _ (v.serve (pay_translate (h K).move) _)).named l).mono fun _ _ v => same v.1 v.2
  cases x with
  | oracle z => exact once (pay_oracle z b.1 (P := (·.Fit (g · ∈ K))) hb (h K).fees.ora (fun x => by simp [deedFee, outside, h₁]) (h K).fees.cell (h K).fees.extra)
  | corrupt => exact same hb l
  | ideal c x => exact once (pay_ite (fun _ => .map _ (pay_kem (h K).fees hb c x)) fun _ => .ret hb)
  | step i run x =>
    rw [front, inFront]; split_ifs
    swap; · exact same hb l
    have give (x) (nf : ∀ p y, x ≠ .inr (.feed p y)) (d₀) {S} (l : S ⊆ K) : Lists f (((giving i x).run b.1).serve (translate false) d₀) S fun r S =>
        ∃ K', r.1.2.Fit (g · ∈ K') ∧ S ⊆ K' ∧ #K' ≤ #K + 1 := by
      rw [giving_run, Sessions.serve_bind']
      refine ((((pay_shadow (h K).fees hG hb i x nf).up (m := 0) (by omega)).serve (pay_translate (h K).move) _).named l).bind fun ⟨y, d⟩ S ⟨hy, l⟩ => ?_
      obtain ⟨K', up, new, c⟩ : ∃ K' : Finset β, K ⊆ K' ∧ (∀ p z a', x = .inr (.give p z) → y.2.procs p = some a' → g (a'.proc.sown i) ∈ K') ∧ #K' ≤ #K + 1 := by
        by_cases v : ∃ p z a', x = .inr (.give p z) ∧ y.2.procs p = some a'
        · obtain ⟨p, z, a', rfl, v⟩ := v
          exact ⟨insert (g (a'.proc.sown i)) K, subset_insert .., fun _ _ _ w w' => by cases w; cases v.symm.trans w'; exact mem_insert_self .., card_insert_le ..⟩
        · exact ⟨K, Subset.refl _, fun p z a' w w' => (v ⟨p, z, a', w, w'⟩).elim, Nat.le_succ _⟩
      exact ((((pay_after (h K').fees hG hb hy (fun _ v => up v) fun p z a' w _ w' => new p z a' w w').up (m := 0) (by omega)).serve (pay_translate (h K').move) _).named
        (l.trans up)).mono fun r S v => ⟨K', v.1, v.2, c⟩
    rw [map_eq_pure_bind, map_eq_pure_bind, Sessions.serve_bind', LawfulMonad.bind_assoc]
    obtain ⟨p, y, rfl⟩ | ⟨nf, e⟩ := step_cases' (W := W) i x
    · rw [feed_run, Sessions.serve_bind', LawfulMonad.bind_assoc]
      refine (((pay_readBy (h K).fees b.1 i p y).serve (pay_translate (h K).move) _).named l).bind fun ⟨z, d⟩ S ⟨_, l⟩ => ?_
      dsimp only
      rw [map_eq_pure_bind, Sessions.serve_bind', LawfulMonad.bind_assoc]
      exact (give (.inr (.give p z)) (fun _ _ e => nomatch e) d l).bind fun r S ⟨K', v, v'⟩ => ⟨K', fit_feed v, v'⟩
    · rw [e]; exact (give x nf _ l).bind fun r S v => v
theorem books_calls (hG : G.Ok) (c : Call G → Bool) (h : Dues (fun x => (c x).toNat) (fun _ => True) o m e tk) {j q A M}
    (h₁ : ∀ z, (c (.inl (.online (.ora z), none))).toNat ≤ j) (h₂ : ∀ x, (c (.inr (.inl (.ask x)))).toNat ≤ j)
    (h₃ : ∀ y, Cell.Plain y → (c (.inr (.inl (.cell y)))).toNat ≤ j) (h₄ : ∀ y, (c (.inr (.inr y))).toNat ≤ j) (hM : Common.Sends Threshold.Move.isOracle A M)
    (hq : j = 0 ∨ ∀ i, Law.Calls Threshold.Move.isOracle (A i) q) : Law.Calls c ((booksBy W pick).run A ()) (0 + (fee G o (3 * m) e tk * M + j * q + m)) := by
  rw [books_play]
  refine (Pay.play (o := Threshold.Move.isOracle) (Inv := (·.1.Fit fun _ => True)) (k := fee G o (3 * m) e tk) (pay_first h) (fun x b hb => ?_)
    (fun y b _ => pay_last h y b.2) hM hq).calls
  by_cases v : x.isOracle
  · rw [if_pos v]
    rcases x with z | _ | _ | _
    exacts [.map _ ((pay_oracle (u := deedFee _ m tk) z b.1 (P := (·.Fit fun _ => True)) hb h₁ h₂ h₃ h₄).serve (pay_translate h.move) _), (nomatch v), (nomatch v), (nomatch v)]
  · rw [if_neg v]; exact pay_front h hG x v hb
theorem books_blind (hG : G.Ok) {A M} (hM : Common.Sends Threshold.Move.isOracle A M) : Blind ((booksBy W pick).run A) M where
  cells := by
    refine Law.calls_mono (books_calls (o := 0) (m := 0) (e := 0) (tk := 0) (j := 0) (q := 0) hG _ ⟨⟨fun _ _ => le_rfl, fun _ _ => le_rfl⟩, fun _ _ _ _ _ => le_rfl, fun _ => le_rfl,
      fun x _ => by cases x <;> exact le_rfl, fun c p => ?_, fun _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ _ => le_rfl, fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ _ => le_rfl, fun _ _ _ _ => Nat.zero_le _, fun _ _ _ _ => rfl, fun _ _ => le_rfl, fun _ => le_rfl⟩ (fun _ => le_rfl) (fun _ => le_rfl) (fun c p => ?_) (fun _ => le_rfl) hM (.inl rfl)) (by simp [fee])
    all_goals
      rcases c with x | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _
      · cases x <;> first | exact le_rfl | exact p.elim
      all_goals first | exact le_rfl | exact p.elim
  rids := books_few hG _ (·.rid) (fun K => ⟨⟨fun _ _ => by simp [outside], fun _ _ => by simp [outside]⟩, fun _ _ _ ⟨_, _, b⟩ k => by cases b <;> simp_all [outside],
    ⟨fun _ => by simp [outside], fun x n => by cases x <;> first | exact le_rfl | exact n.elim, fun _ _ => by simp [outside], fun _ => by simp [outside],
      fun _ _ _ => by simp [outside], fun _ _ _ => by simp [outside, *], fun _ _ _ => by simp [outside, *], fun _ _ => by simp [outside], fun _ _ _ => by simp [outside],
      fun _ _ _ => by simp [outside], fun _ _ _ _ => by simp [outside], fun _ _ _ _ => by simp [outside], fun _ _ => le_rfl, fun _ => by simp [outside]⟩⟩) (fun _ => rfl) hM
  sown := books_few hG _ id (fun K => ⟨⟨fun _ _ => by simp [outside], fun _ _ => by simp [outside]⟩, fun _ _ _ _ _ => by simp [outside],
    ⟨fun _ => by simp [outside], fun x n => by cases x <;> first | exact le_rfl | exact n.elim, fun _ _ => by simp [outside], fun _ => by simp [outside],
      fun _ _ k => by simpa [outside] using k, fun _ _ _ => by simp [outside], fun _ _ _ => by simp [outside], fun _ _ => by simp [outside], fun _ _ _ => by simp [outside],
      fun _ _ _ => by simp [outside], fun _ _ _ _ => by simp [outside], fun _ _ _ _ => by simp [outside], fun _ _ => le_rfl, fun _ => by simp [outside]⟩⟩) (fun _ => rfl) hM
theorem books_gains (hG : G.Ok) {A M} {v : Gains} (hv : v.Bounds Threshold.Move.isOracle A) (hM : Common.Sends Threshold.Move.isOracle A M) :
    (v.under id (own G M)).Bounds Call.marked ((booksBy W pick).run A) := by
  have h := dues_of (G := G) Call.marked (o := 1) (m := 0) (e := 1) (fun _ => le_rfl) (fun x _ w => by simpa [Call.marked] using w) (fun _ => le_rfl) (fun _ => le_rfl)
    (fun x w => by cases x <;> first | rfl | exact (w rfl).elim) fun _ => le_rfl
  refine (tools.passes _ _ _ _ _ _ _ _ (booksBy W pick) _ Call.marked id fun x b w => ?_).1 ⟨blank W⟩ A v _
    (own_of (L := booksBy W pick) (a := 0) (k := fee G 1 0 1 0) (z := 0) (Inv := fun b : Books W × Dict G => b.1.Fit fun _ => True) (fun _ => pay_alone (pay_first h))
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

end MoulinHelped.Sealed.OnBytes.ChosenMoves.RealKem
