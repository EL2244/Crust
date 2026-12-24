import Refine.MoulinSealedBound.Moves.Filed.Statement
import Refine.MoulinSealedBound.Moves.Proof.Says
import Refine.MoulinSealedBound.Moves.Proof.Bounds
import Refine.MoulinSealedBound.Moves.Proof.Whole
import MoulinMajority.Sealed.OnBytes.Moves.Filed.Main
import Common.Tools.Prog
/-! # The caller in front of the code is the caller on bytes -/
noncomputable section
namespace Refine.MoulinSealedBound.Moves.Filed
open Classical Finset Function Common Common.Threshold MoulinMajority Shared.Games Moulin.Proof
open MoulinMajority.Sealed.OnBytes.Moves MoulinMajority.Sealed.OnBytes.Moves.Making
open MoulinMajority.Sealed.OnBytes.Moves.Making.Filed (Offer Notes Moving serve opening halting forging stepping)
open MoulinMajority.Sessions (types)
variable {G : Setup} {α β γ : Type} {T : Site} {K : MoulinMajority.Kem}

theorem transfer_holds : Transfer := fun _ _ _ r hT =>
  ⟨chance_le wishes using_holds making_holds moving_holds r hT (reads_log fun f w => Stored w f.1 ∧ ¬ Excused w f.1 f.2.1 ∧ Budget w ∧ Caps w),
    chance_le wishes using_holds making_holds moving_holds r hT (reads_log fun f w => Stored w f.1 ∧ ¬ ExcusedHere w f.1 f.2.1 ∧ Budget w ∧ Caps w),
    chance_le wishes using_holds making_holds moving_holds r hT (reads_found fun w => Budget w ∧ Caps w)⟩

/-- Down to the code and up again, the program is the same. -/
def Plain (p : Moving T K G β) : Prop := (p.via (lower T K)).via (passed T K) = p
theorem plain_of {p q : Moving T K G β} (e : p = q) (h : Plain q) : Plain p := e ▸ h
theorem plain_assoc {δ : Type} {p : Moving T K G β} {f : β → Moving T K G γ} {g : γ → Moving T K G δ} (h : Plain p) (k : ∀ a, Plain (f a >>= g)) : Plain (p >>= f >>= g) :=
  plain_of (LawfulMonad.bind_assoc ..) (by unfold Plain at *; rw [Common.via_bind, Common.via_bind, h]; exact congrArg _ (funext k))
theorem plain_pure (a : β) : Plain (pure a : Moving T K G β) := rfl
theorem plain_bind {p : Moving T K G β} {f : β → Moving T K G γ} (h : Plain p) (k : ∀ a, Plain (f a)) : Plain (p >>= f) := by
  unfold Plain at *; rw [Common.via_bind, Common.via_bind, h]; exact congrArg _ (funext k)
theorem plain_map {p : Moving T K G β} (f : β → γ) (h : Plain p) : Plain (f <$> p) := plain_bind h fun _ => rfl
theorem plain_ite {c : Prop} [Decidable c] {p q : Moving T K G β} (h : Plain p) (k : Plain q) : Plain (if c then p else q) := by split <;> assumption
theorem plain_each {n} {f : Fin n → Moving T K G β} (h : ∀ i, Plain (f i)) : Plain (each n f) := by
  unfold Plain; rw [Common.via_each, Common.via_each]; exact congrArg _ (funext h)
theorem plain_fn (f : Fun) : Plain (Making.Filed.asking (fn f) : Moving T K G _) := rfl
theorem plain_low (p : Moulin.Proof.Box.X β) :
    Plain (Making.Filed.asking ((low (G := G) p).via (T.oracle (fun _ => []) (fun _ => []) fun _ => [])) : Moving T K G β) := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
  | ask z k ih => exact congrArg (Prog.ask (Threshold.Move.oracle (S := onBytes T K G) (.inl z))) (funext ih)
theorem plain_opening : Plain (opening : Moving T K G Notes) := by
  refine plain_bind (plain_each fun j => rfl) fun pk => plain_map _ ?_
  refine plain_of (Common.via_map ..) (plain_map _ (plain_of (Common.via_each ..) (plain_each fun j => plain_fn _)))
/-- The reply without its notes. -/
abbrev back (y : Option (Said G × List (Note (types G Unit))) × Notes) : Moving T K G (Option (Said G) × Notes) := .ret (y.1.map (·.1), y.2)
theorem plain_step {i run x} (s : Notes) (c : Short (G := G) x) : Plain (stepping i run x s >>= back : Moving T K G _) := by
  show ((passed T K (.step i run x)).bind _) = _
  rw [passed, if_pos c]
  exact congrArg (Prog.ask _) (funext fun y => by cases y <;> rfl)
theorem plain_offer (x : Ask G) (s : Notes) : Plain ((offer T K x).serve (serve false) s) := by
  rcases x with (z | f | j | ⟨i, run, x⟩) | ⟨i, run, p, task, period, seed, key, known, report, σ⟩ | ⟨i, run, r, report⟩
  · rfl
  · rfl
  · rfl
  · rw [offer]; split
    swap; · rfl
    rename_i c
    show Plain (serve false (.move (.step i run x)) s >>= back)
    rw [serve]; split
    exacts [rfl, plain_step s c]
  · rw [offer]; split
    swap; · rfl
    rename_i c
    show Plain (serve false (.join i run p task period seed key known report σ) s >>= back)
    refine plain_assoc (plain_fn _) fun u => plain_assoc (plain_low _) fun v => ?_
    split
    swap; · rfl
    unfold Making.Filed.starting; split
    · exact plain_step _ c
    · exact plain_step _ c
  · show Plain (serve false (.approve i run r report) s >>= back)
    refine plain_assoc (plain_fn _) fun u => ?_
    dsimp only
    split
    exacts [plain_step _ trivial, rfl]
theorem plain_serve (p : Prog (Ask G) Ask.Reply β) (s : Notes) : Plain ((p.via (offer T K)).serve (serve false) s) := by
  rw [Common.serve_via]
  induction p generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b s)
  | ask x k ih => exact plain_bind (plain_offer x s) fun y => ih _ _
theorem lifts : Lifts := fun G T K α B => funext fun y => (lift_eq ..).trans (plain_bind plain_opening fun s => plain_map _ (plain_serve _ s))

theorem offer_calls (o : Offer T K G → Bool) (o' : Ask G → Bool) (h₁ : ∀ z, o (.move (.oracle (.inl z))) = o' (.call (.ora z))) (h₂ : ∀ f, o (.move (.oracle (.inr (.inl f)))) = o' (.call (.fn f)))
    (h₃ : ∀ i run x, o (.move (.step i run x)) = o' (.call (.step i run x))) (h₄ : ∀ j, o (.move (.ideal none j)) = o' (.call (.key j)))
    (h₅ : ∀ i run p task period seed key known report σ, o (.join i run p task period seed key known report σ) = o' (.join i run p task period seed key known report σ))
    (h₆ : ∀ i run r report, o (.approve i run r report) = o' (.approve i run r report))
    (p : Prog (Ask G) Ask.Reply α) : ∀ n, Law.Calls o' p n → Law.Calls o (p.via (offer T K)) n := by
  induction p with
  | ret a => exact fun _ _ => trivial
  | draw q k ih => exact fun n u b m => ih b n (u b m)
  | ask x k ih =>
    intro n u
    rcases x with (z | f | j | ⟨i, run, x⟩) | ⟨i, run, p, task, period, seed, key, known, report, σ⟩ | ⟨i, run, r, report⟩
    · exact ⟨h₁ z ▸ u.1, fun r => h₁ z ▸ ih r _ (u.2 r)⟩
    · exact ⟨h₂ f ▸ u.1, fun r => h₂ f ▸ ih r _ (u.2 r)⟩
    · exact ⟨h₄ j ▸ u.1, fun r => h₄ j ▸ ih _ _ (u.2 _)⟩
    · by_cases c : Short x
      · simp only [Prog.via, offer, if_pos c]; exact ⟨h₃ i run x ▸ u.1, fun r => h₃ i run x ▸ ih _ _ (u.2 _)⟩
      · simp only [Prog.via, offer, if_neg c]; exact Law.calls_mono (ih _ _ (u.2 none)) (Nat.sub_le ..)
    · by_cases c : Short (G := G) (.inr (.open p task period seed (some key)))
      · simp only [Prog.via, offer, if_pos c]; exact ⟨h₅ .. ▸ u.1, fun r => h₅ i run p task period seed key known report σ ▸ ih _ _ (u.2 _)⟩
      · simp only [Prog.via, offer, if_neg c]; exact Law.calls_mono (ih _ _ (u.2 none)) (Nat.sub_le ..)
    · exact ⟨h₆ .. ▸ u.1, fun y => h₆ i run r report ▸ ih _ _ (u.2 _)⟩
variable (T K) in
/-- The same step as a layer. -/
def raise (G : Setup) (α : Type) : Common.Layer (Party G → Option (Dig × Dig)) (Ask.Reply (G := G)) α (Making.Start T K G) (Offer.Reply (T := T) (K := K) (G := G)) α where
  σ := Unit
  Z := Empty
  V := Nothing
  ν e := e.elim
  first y := pure (fun i => (y.2 i).map fun s => (s.1.2.seed, s.1.1.1.2), ())
  host x s := (·, s) <$> (offer T K x).via fun z => .ask (.inl z) .ret
  last a _ := pure a
theorem raise_eq (B : Client G α) : (raise T K G α).run B = raised T K B := funext fun y => by
  have (p : Prog (Ask G) Ask.Reply α) (U) : Prod.fst <$> (p.serve (raise T K G α).host () >>= fun r => (raise T K G α).last r.1 r.2).serve (keeps (raise T K G α).ν) U = p.via (offer T K) := by
    induction p with
    | ret a => rfl
    | draw q k ih => exact congrArg (Prog.draw q) (funext ih)
    | ask x k ih =>
      rcases x with (z | f | j | ⟨i, run, x⟩) | ⟨i, run, p, task, period, seed, key, known, report, σ⟩ | ⟨i, run, r, report⟩
      · exact congrArg (Prog.ask _) (funext ih)
      · exact congrArg (Prog.ask _) (funext ih)
      · exact congrArg (Prog.ask _) (funext fun y => ih _)
      · by_cases c : Short x
        · simp only [Prog.serve, Prog.via, raise, offer, if_pos c]; exact congrArg (Prog.ask _) (funext fun y => ih _)
        · simp only [Prog.serve, Prog.via, raise, offer, if_neg c]; exact ih _
      · by_cases c : Short (G := G) (.inr (.open p task period seed (some key)))
        · simp only [Prog.serve, Prog.via, raise, offer, if_pos c]; exact congrArg (Prog.ask _) (funext fun y => ih _)
        · simp only [Prog.serve, Prog.via, raise, offer, if_neg c]; exact ih _
      · exact congrArg (Prog.ask _) (funext fun y => ih _)
  exact this _ _
theorem raised_gains {B : Client G α} {M} {v : Gains} (h : Sends Ask.isOra B M) :
    (v.Bounds Ask.isOra B → v.Bounds Offer.isOracle (raised T K B)) ∧ (v.Back Ask.isOra B → v.Back Offer.isOracle (raised T K B)) := by
  have profile : (raise T K G α).Profile Ask.isOra Offer.isOracle id := fun x s u => by
    rcases x with (z | f | j | ⟨i, run, x⟩) | _ | _
    · exact ⟨.ask (.inl (.move (.oracle (.inl z)))) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    · exact ⟨.ask (.inl (.move (.oracle (.inr (.inl f))))) .ret, rfl, fun k => ⟨rfl, le_rfl, fun _ => trivial⟩⟩
    all_goals cases u
  have steps : (raise T K G α).Steps Ask.isOra (onBelow Offer.isOracle) (fun _ => True) 0 := ⟨fun _ => trivial, fun x s u _ => by
    rcases x with (z | f | j | ⟨i, run, x⟩) | ⟨i, run, p, task, period, seed, key, known, report, σ⟩ | ⟨i, run, r, report⟩
    · exact (u rfl).elim
    · exact (u rfl).elim
    · exact ⟨le_rfl, fun _ => trivial⟩
    · by_cases c : Short x
      · simp only [raise, offer, if_pos c]; exact ⟨le_rfl, fun _ => trivial⟩
      · simp only [raise, offer, if_neg c]; trivial
    · by_cases c : Short (G := G) (.inr (.open p task period seed (some key)))
      · simp only [raise, offer, if_pos c]; exact ⟨le_rfl, fun _ => trivial⟩
      · simp only [raise, offer, if_neg c]; trivial
    · exact ⟨le_rfl, fun _ => trivial⟩, fun _ _ _ => trivial⟩
  have own := (Hop.owns _ _ _ _ _ _ _ _ (raise T K G α) _ _ B M h).1 _ _ steps
  have same : v.under id 0 = v := by cases v; simp [Gains.under]
  rw [← raise_eq]
  refine ⟨fun hv => ?_, fun hv => ?_⟩
  · have := (Hop.passes _ _ _ _ _ _ _ _ (raise T K G α) _ _ _ profile).1 ⟨()⟩ B v _ own hv
    rwa [zero_mul, same] at this
  · have := Hop.back.1 _ _ _ _ _ _ _ _ (raise T K G α) _ _ _ B v _ profile ⟨()⟩ own hv
    rwa [zero_mul, same] at this
theorem counts : Counts := fun G T K α B n M S v =>
  ⟨fun h y => offer_calls _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) _ _ (h _),
    fun h y => offer_calls _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ x => by rcases x with _ | _ | _ | _ <;> rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) _ _ (h _),
    fun h => ⟨fun y => offer_calls _ _ (fun _ => rfl) (fun _ => rfl) (fun _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl) _ _ (h _), raised_gains h⟩⟩
theorem to_gain {r} {win win' : Goal (layered (wire G)) α} {B : Client G α} (h : chance T K r win (behind T K B) ≤ reach T K win ((lift T K G α).run (behind T K B))) :
    chance T K r win (behind T K B) ≤ Making.Filed.gain T K win (Making.Filed.behind (raised T K B)) + reach T K win' (Making.Filed.behind (raised T K B)) :=
  h.trans (lifts G T K α B ▸ Making.Filed.third_bound G T K α win win' _)
theorem derives : Derives := fun G T K r blank v M hT pos => by
  intro A H fit e
  have t := transfer_holds G T K r hT
  have d := Making.Filed.trust_derived G T K blank v M hT.laid.ok pos
  exact ⟨fun B f => ⟨(to_gain (t.1 _)).trans (add_le_add (d.1 _ f).1 le_rfl), (to_gain (t.2.1 _)).trans (add_le_add (d.1 _ f).2 le_rfl)⟩,
    fun B f => (to_gain (t.2.2 _)).trans (add_le_add (d.2 _ f) le_rfl)⟩
theorem bounded : Bounded := fun G T K r blank n M S hT co pos f => by
  intro A x fit e
  have t := transfer_holds G T K r hT
  have b := Making.Filed.caller_bounded G T K blank n M S hT.kem hT.even co pos f
  have up {α} (B : Client G α) (h : fit B) := let c := counts G T K α B n M S (.counted 0); And.intro (c.2.2 h.1).1 (And.intro (c.2.1 h.2.1) (c.1 h.2.2))
  have part {α} (B : Client G α) (h : fit B) := Making.Filed.caller_counts G T K α blank (raised T K B) n 0 0 M S (up B h).1 (up B h).2.1
  refine ⟨fun B h => ⟨(to_gain (win' := forged) (t.1 _)).trans (add_le_add (b.1 _ (up B h)).1 ?_), (to_gain (win' := forgedHere) (t.2.1 _)).trans (add_le_add (b.1 _ (up B h)).2 ?_)⟩,
    fun B pre h => (to_gain (win' := RealKem.exposed (wire G)) (t.2.2 _)).trans (add_le_add (b.2 _ pre (up B h)) ?_)⟩
  · exact (Making.unforgeable G T K _ _ S _ hT.kem hT.even co f ((part B h).2.2.1 (up B h).2.2).1 (part B h).2.1.1).trans_eq (by simp only [trusting, add_zero]; rfl)
  · exact Making.unforgeable_here G T K _ _ S _ hT.kem hT.even co f ((part B h).2.2.1 (up B h).2.2).1 (part B h).2.1.1
  · exact Making.secret G T K _ _ S pre _ hT.kem hT.even co f ((part B h).2.2.1 (up B h).2.2).1 (part B h).2.1.1
theorem applies : Applies := fun G T K α blank n d h M S B a m s => by
  have c := counts G T K α B.shadow 0 M S (.quantum n d h)
  have k := Making.Filed.caller_counts G T K α blank (raised T K B.shadow) n d h M S (c.2.2 m).1 (c.2.1 s)
  have b := k.2.2.2.1 ((c.2.2 m).2.1 ((Hop.meets _ _ _ _ Ask.isOra).2 B n d h a))
  have b' := k.2.2.2.2 ((c.2.2 m).2.2 ((Hop.back.2.1 _ _ _ _ Ask.isOra).2 B n d h a))
  exact ⟨⟨b.1, b'.1, k.2.1.1⟩, b.2, b'.2, k.2.1.2⟩
end Refine.MoulinSealedBound.Moves.Filed
